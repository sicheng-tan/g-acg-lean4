"""Optional Search Plugin: Constructive Program Evolution with AST Novelty Filtering.

For Type II (existence spectrum) and Type III (extremal gap) problems where direct
object perturbation hits combinatorial scaling walls, evolves executable Python
construction programs `def construct(n: int) -> Any` with MAP-Elites archiving.
"""

from __future__ import annotations

import ast
import hashlib
import math
from dataclasses import dataclass, field
from typing import Any, Callable

from ..core.verifier_sandbox import SAFE_BUILTINS, validate_safe_python


def ast_structural_fingerprint(code: str) -> str:
    """Compute identifier-normalized AST hash for code novelty rejection sampling."""
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return hashlib.sha256(code.encode("utf-8")).hexdigest()[:16]

    tokens: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            tokens.append(f"C:{type(node.value).__name__}:{node.value}")
        elif isinstance(node, ast.Name):
            tokens.append("VAR")
        else:
            tokens.append(type(node).__name__)
    return hashlib.sha256("|".join(tokens).encode("utf-8")).hexdigest()[:16]


@dataclass
class ProgramCandidate:
    prog_id: str
    code: str
    fingerprint: str
    fitness: float
    scales_solved: list[int] = field(default_factory=list)
    descriptor: tuple[Any, ...] = ()
    error: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "prog_id": self.prog_id,
            "fingerprint": self.fingerprint,
            "fitness": round(self.fitness, 5),
            "scales_solved": self.scales_solved,
            "descriptor": list(self.descriptor),
            "error": self.error,
        }


class ProgramEvolutionArchive:
    """MAP-Elites archive + AST novelty rejection sampler for evolving construction programs."""

    def __init__(self) -> None:
        self.seen_fingerprints: set[str] = set()
        self.archive: dict[tuple[Any, ...], ProgramCandidate] = {}
        self.rejected_duplicates: int = 0
        self.evaluated_count: int = 0

    def compile_constructor(self, code: str) -> tuple[Callable[[int], Any] | None, str | None]:
        errors = validate_safe_python(code)
        if errors:
            return None, "; ".join(errors)
        env: dict[str, Any] = {"__builtins__": SAFE_BUILTINS, "math": math}
        try:
            exec(compile(code, "<g_acg_constructor>", "exec"), env, env)
        except Exception as exc:
            return None, f"Exec error: {exc}"
        fn = env.get("construct")
        if not callable(fn):
            return None, "Program must define `def construct(n: int): ...`"
        return fn, None

    def evaluate_and_insert(
        self,
        prog_id: str,
        code: str,
        scales: list[int],
        scorer_fn: Callable[[int, Any], tuple[bool, float]],
    ) -> dict[str, Any]:
        """Evaluate a candidate construction program across `scales` with novelty rejection."""
        fp = ast_structural_fingerprint(code)
        if fp in self.seen_fingerprints:
            self.rejected_duplicates += 1
            return {
                "prog_id": prog_id,
                "status": "rejected_duplicate",
                "fingerprint": fp,
            }
        self.seen_fingerprints.add(fp)
        self.evaluated_count += 1

        fn, err = self.compile_constructor(code)
        if fn is None:
            cand = ProgramCandidate(
                prog_id=prog_id,
                code=code,
                fingerprint=fp,
                fitness=-math.inf,
                error=err,
            )
            return {"prog_id": prog_id, "status": "compile_error", "candidate": cand.to_dict()}

        solved: list[int] = []
        scores: list[float] = []
        run_err: str | None = None
        for n in scales:
            try:
                obj = fn(n)
                ok, sc = scorer_fn(n, obj)
                scores.append(float(sc))
                if ok:
                    solved.append(n)
            except Exception as exc:
                run_err = f"n={n}: {exc}"
                scores.append(-1e6)
                break

        mean_score = sum(scores) / max(1, len(scores))
        fitness = len(solved) * 100.0 + mean_score
        code_len_bucket = min(5, len(code.splitlines()) // 10)
        descriptor = (len(solved), code_len_bucket)

        cand = ProgramCandidate(
            prog_id=prog_id,
            code=code,
            fingerprint=fp,
            fitness=fitness,
            scales_solved=solved,
            descriptor=descriptor,
            error=run_err,
        )
        prev = self.archive.get(descriptor)
        inserted = prev is None or cand.fitness > prev.fitness
        if inserted:
            self.archive[descriptor] = cand

        return {
            "prog_id": prog_id,
            "status": "inserted_elite" if inserted else "evaluated",
            "candidate": cand.to_dict(),
        }

    def top_elites(self, k: int = 5) -> list[dict[str, Any]]:
        elites = sorted(self.archive.values(), key=lambda c: -c.fitness)
        return [c.to_dict() for c in elites[:k]]

    def summary(self) -> dict[str, Any]:
        return {
            "evaluated_count": self.evaluated_count,
            "rejected_duplicates": self.rejected_duplicates,
            "archive_niches": len(self.archive),
            "top_elites": self.top_elites(5),
        }
