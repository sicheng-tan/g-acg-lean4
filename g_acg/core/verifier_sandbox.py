"""Stage 3.5 Executable Conjecture Verifier Sandbox (P0 Upgrade).

Eliminates LLM overclaimed empirical coverage (e.g. CONJ-0001 claiming 100% coverage
when actual holdout coverage was 63.6%) by safely executing each conjecture's Python
predicate on D_train and D_hold before Guide evaluation, and enables hot-loading
verified predicates back into Round t+1 peeling/CEGAR.
"""

from __future__ import annotations

import ast
import math
import signal
import threading
import time
from collections import Counter, deque
from typing import Any, Callable

from .adapter import EvalResult


class _SandboxTimeout(Exception):
    """Raised when an untrusted predicate exceeds its wall-clock time budget."""


SAFE_BUILTINS: dict[str, Any] = {
    "abs": abs,
    "all": all,
    "any": any,
    "bin": bin,
    "bool": bool,
    "chr": chr,
    "dict": dict,
    "divmod": divmod,
    "enumerate": enumerate,
    "filter": filter,
    "float": float,
    "frozenset": frozenset,
    "hash": hash,
    "hex": hex,
    "int": int,
    "isinstance": isinstance,
    "iter": iter,
    "len": len,
    "list": list,
    "map": map,
    "max": max,
    "min": min,
    "next": next,
    "oct": oct,
    "ord": ord,
    "pow": pow,
    "range": range,
    "reversed": reversed,
    "round": round,
    "set": set,
    "slice": slice,
    "sorted": sorted,
    "str": str,
    "sum": sum,
    "tuple": tuple,
    "zip": zip,
    # Safe standard exception classes for defensive parsing in predicates
    "Exception": Exception,
    "IndexError": IndexError,
    "KeyError": KeyError,
    "StopIteration": StopIteration,
    "TypeError": TypeError,
    "ValueError": ValueError,
    "ZeroDivisionError": ZeroDivisionError,
}

FORBIDDEN_AST_NODES = (
    ast.Import,
    ast.ImportFrom,
    ast.Global,
    ast.Nonlocal,
    ast.With,
    ast.AsyncWith,
    ast.Raise,
)

FORBIDDEN_NAMES = {
    "open",
    "exec",
    "eval",
    "compile",
    "__import__",
    "getattr",
    "setattr",
    "delattr",
    "globals",
    "locals",
    "vars",
    "input",
    "breakpoint",
}


def validate_safe_python(code: str) -> list[str]:
    """Static AST security check ensuring predicate code is pure, side-effect-free Python."""
    errors: list[str] = []
    try:
        tree = ast.parse(code)
    except SyntaxError as exc:
        return [f"SyntaxError: {exc}"]
    for node in ast.walk(tree):
        if isinstance(node, FORBIDDEN_AST_NODES):
            errors.append(f"Disallowed AST node: {type(node).__name__}")
        elif isinstance(node, ast.Delete):
            # Allow local container subscript deletion (e.g. `del d[k]` in DFS backtracking),
            # while blocking attribute/global deletion.
            if not all(isinstance(t, ast.Subscript) for t in node.targets):
                errors.append("Disallowed AST node: Delete (non-subscript target)")
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            errors.append(f"Disallowed identifier: {node.id}")
        elif isinstance(node, ast.Attribute) and node.attr.startswith("__"):
            errors.append(f"Disallowed dunder attribute: {node.attr}")
    return errors


def compile_safe_predicate(code: str) -> tuple[Callable[[dict[str, Any]], bool] | None, str | None]:
    """Compile a sandboxed Python predicate `def check(ev: dict) -> bool` or single expression.

    `ev` passed at runtime is a dict with keys:
      - `obj_id`, `scale`, `poly`, `features`, `metadata`, `secondary_predicates`.
    """
    code = (code or "").strip()
    if not code:
        return None, "Empty predicate code"
    errors = validate_safe_python(code)
    if errors:
        return None, "; ".join(errors)

    env: dict[str, Any] = {
        "__builtins__": SAFE_BUILTINS,
        "math": math,
        "Counter": Counter,
        "deque": deque,
    }
    try:
        if "def check(" in code:
            exec(compile(code, "<g_acg_predicate>", "exec"), env, env)
            fn = env.get("check")
            if not callable(fn):
                return None, "Code did not define callable `check(ev)`"
            return lambda ev_dict: bool(fn(ev_dict)), None
        # Support concise single-line boolean expression referencing `ev` or `f` (= ev['features'])
        expr_code = compile(code, "<g_acg_expr>", "eval")

        def eval_expr(ev_dict: dict[str, Any]) -> bool:
            local_ns = {"ev": ev_dict, "f": ev_dict.get("features", {})}
            return bool(eval(expr_code, env, local_ns))

        return eval_expr, None
    except Exception as exc:
        return None, f"Compilation error: {exc}"


def eval_result_to_sandbox_dict(ev: EvalResult) -> dict[str, Any]:
    """Convert EvalResult to a read-only dict WITHOUT target_holds to prevent leakage."""
    return {
        "obj_id": ev.obj_id,
        "scale": ev.scale,
        "poly": list(ev.poly) if ev.poly is not None else None,
        "features": dict(ev.features),
        "metadata": dict(ev.metadata),
    }


class ConjectureVerifierSandbox:
    """Empirically tests executable conjectures on D_train and unseen D_hold."""

    def __init__(self, timeout_sec: float = 45.0) -> None:
        self.timeout_sec = float(timeout_sec)

    def verify_conjecture(
        self,
        conjecture: dict[str, Any],
        train_evals: list[EvalResult],
        holdout_evals: list[EvalResult],
        timeout_sec: float | None = None,
    ) -> dict[str, Any]:
        """Measure exact TP/FP/TN/FN and true residual/gap impact on D_train & D_hold."""
        limit_sec = float(self.timeout_sec if timeout_sec is None else timeout_sec)
        code = str(conjecture.get("python_predicate", "")).strip()
        kind = str(conjecture.get("kind", "necessary"))
        fn, err = compile_safe_predicate(code)
        if fn is None:
            return {
                "conjecture_id": conjecture.get("id"),
                "executable": False,
                "error": err,
                "passed_empirical_gate": False,
            }

        deadline = time.monotonic() + limit_sec

        def score_split(evals: list[EvalResult]) -> dict[str, Any]:
            tp = fp = tn = fn_cnt = 0
            residual_covered = 0
            residual_total = 0
            false_positives: list[str] = []
            false_negatives: list[str] = []
            runtime_errors: list[str] = []

            for ev in evals:
                if time.monotonic() > deadline:
                    raise _SandboxTimeout(f"Predicate execution exceeded {limit_sec:.1f}s")
                if ev.target_holds and ev.covered_by_known is None:
                    residual_total += 1
                try:
                    pred = bool(fn(eval_result_to_sandbox_dict(ev)))
                except _SandboxTimeout:
                    raise
                except Exception as exc:
                    runtime_errors.append(f"{ev.obj_id}: {exc}")
                    if len(runtime_errors) >= 3:
                        break
                    continue

                if ev.target_holds and pred:
                    tp += 1
                    if ev.covered_by_known is None:
                        residual_covered += 1
                elif not ev.target_holds and pred:
                    fp += 1
                    if len(false_positives) < 5:
                        false_positives.append(ev.obj_id)
                elif ev.target_holds and not pred:
                    fn_cnt += 1
                    if len(false_negatives) < 5:
                        false_negatives.append(ev.obj_id)
                else:
                    tn += 1

            return {
                "total": len(evals),
                "tp": tp,
                "fp": fp,
                "tn": tn,
                "fn": fn_cnt,
                "residual_covered": residual_covered,
                "residual_total": residual_total,
                "residual_coverage_gain": round(residual_covered / max(1, residual_total), 4),
                "negative_pruning_rate": round(tn / max(1, tn + fp), 4),
                "false_positives": false_positives,
                "false_negatives": false_negatives,
                "runtime_errors": runtime_errors,
            }

        use_sigalrm = (
            hasattr(signal, "SIGALRM")
            and hasattr(signal, "setitimer")
            and threading.current_thread() is threading.main_thread()
            and limit_sec > 0
        )
        old_handler = None

        def _alarm_handler(_signum: int, _frame: Any) -> None:
            raise _SandboxTimeout(f"Predicate execution exceeded {limit_sec:.1f}s")

        try:
            if use_sigalrm:
                old_handler = signal.signal(signal.SIGALRM, _alarm_handler)
                signal.setitimer(signal.ITIMER_REAL, limit_sec)
            tr = score_split(train_evals)
            ho = score_split(holdout_evals)
        except _SandboxTimeout as exc:
            return {
                "conjecture_id": conjecture.get("id"),
                "executable": True,
                "error": str(exc),
                "passed_empirical_gate": False,
                "verdict": "timeout",
            }
        finally:
            if use_sigalrm:
                signal.setitimer(signal.ITIMER_REAL, 0.0)
                if old_handler is not None:
                    signal.signal(signal.SIGALRM, old_handler)

        has_err = bool(tr["runtime_errors"] or ho["runtime_errors"])
        if has_err:
            passed = False
            verdict = "runtime_error"
        elif kind == "sufficient":
            # Sound sufficient condition must have 0 FP on BOTH train and holdout
            passed = (tr["fp"] == 0 and ho["fp"] == 0 and (tr["tp"] + ho["tp"]) > 0)
            verdict = "sound_sufficient" if passed else "refuted_fp_exists"
        elif kind == "necessary":
            # Sound necessary condition must have 0 FN on BOTH train and holdout and prune >=1 negative
            passed = (tr["fn"] == 0 and ho["fn"] == 0 and (tr["tn"] + ho["tn"]) > 0)
            verdict = "sound_necessary" if passed else "refuted_fn_exists"
        elif kind == "formula":
            # Biconditional / exact slice characterization: check 0 FP and 0 FN or note mismatches
            passed = (tr["fp"] == 0 and tr["fn"] == 0 and ho["fp"] == 0 and ho["fn"] == 0)
            verdict = "exact_match" if passed else "mismatch_found"
        else:
            passed = True
            verdict = "checked_informational"

        return {
            "conjecture_id": conjecture.get("id"),
            "kind": kind,
            "executable": True,
            "passed_empirical_gate": passed,
            "verdict": verdict,
            "train": tr,
            "holdout": ho,
        }
