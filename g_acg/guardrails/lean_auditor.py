"""Dual-Track Zero-Trust Lean 4 Auditor & Failure Diagnostic Extractor (Upgrade #4)."""

from __future__ import annotations

import re
import subprocess
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any


FORBIDDEN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "extern",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


@dataclass
class FailureDiagnostic:
    """Structured proof failure parsed for Prove-or-Disprove Split & feedback queue."""

    file_path: str
    line: int | None
    kind: str  # "unsolved_goals" | "type_mismatch" | "unknown_identifier" | "forbidden_construct" | "axiom_violation" | "other"
    message: str
    stuck_goal: str | None = None
    suggested_split: str = "prove_or_disprove_subgoal"


@dataclass
class LeanAuditReport:
    """Zero-trust audit result for a Lean 4 module or theorem list."""

    target: str
    build_ok: bool
    forbidden_hits: list[dict[str, Any]] = field(default_factory=list)
    axioms_ok: bool | None = None
    nonstandard_axioms: dict[str, list[str]] = field(default_factory=dict)
    diagnostics: list[FailureDiagnostic] = field(default_factory=list)
    raw_output_tail: str = ""

    @property
    def fully_certified(self) -> bool:
        return (
            self.build_ok
            and len(self.forbidden_hits) == 0
            and (self.axioms_ok is not False)
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "target": self.target,
            "build_ok": self.build_ok,
            "fully_certified": self.fully_certified,
            "forbidden_hits": self.forbidden_hits,
            "axioms_ok": self.axioms_ok,
            "nonstandard_axioms": self.nonstandard_axioms,
            "diagnostics": [asdict(d) for d in self.diagnostics[:10]],
            "raw_output_tail": self.raw_output_tail[-2000:],
        }


class LeanAuditor:
    """Runs zero-trust Lean 4 static, build (`--wfail`), and axiom audits."""

    def __init__(self, project_root: Path) -> None:
        self.project_root = Path(project_root)

    def scan_forbidden_constructs(self, lean_files: list[Path]) -> list[dict[str, Any]]:
        """Static audit rejecting sorry / admit / axiom / native_decide / unsafe."""
        pattern = re.compile(r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b")
        hits: list[dict[str, Any]] = []
        for path in lean_files:
            if not path.exists():
                continue
            in_block_comment = False
            for lineno, raw_line in enumerate(
                path.read_text(encoding="utf-8").splitlines(), start=1
            ):
                line = raw_line
                if "/-" in line:
                    in_block_comment = True
                if "-/" in line:
                    in_block_comment = False
                    continue
                if in_block_comment:
                    continue
                # Strip single-line comments
                code_part = line.split("--", 1)[0]
                for m in pattern.finditer(code_part):
                    hits.append(
                        {
                            "file": str(path),
                            "line": lineno,
                            "token": m.group(1),
                            "snippet": code_part.strip()[:120],
                        }
                    )
        return hits

    @staticmethod
    def parse_lean_errors(output: str) -> list[FailureDiagnostic]:
        """Parse Lean 4 compiler errors and --wfail warnings, extracting stuck goals."""
        diagnostics: list[FailureDiagnostic] = []
        err_re = re.compile(r"(error|warning):\s*(.+?):(\d+):\d+:\s*(.+)")
        lines = output.splitlines()
        i = 0
        while i < len(lines):
            m = err_re.search(lines[i])
            if m:
                sev, fpath, lno, msg = m.group(1), m.group(2), int(m.group(3)), m.group(4).strip()
                # Collect goal/context block until next error/warning/info header
                block: list[str] = []
                j = i + 1
                next_hdr_re = re.compile(r"^(error|warning|info):\s|\S+:\d+:\d+:\s*(error|warning|info):")
                while j < len(lines) and not next_hdr_re.match(lines[j]):
                    if lines[j].strip():
                        block.append(lines[j])
                    j += 1
                    if len(block) >= 12:
                        break
                goal_text = "\n".join(block) if block else None
                if "unsolved goals" in msg:
                    kind = "unsolved_goals"
                elif "type mismatch" in msg:
                    kind = "type_mismatch"
                elif "unknown identifier" in msg or "unknown constant" in msg:
                    kind = "unknown_identifier"
                elif sev == "warning":
                    kind = "warning"
                else:
                    kind = "other"
                diagnostics.append(
                    FailureDiagnostic(
                        file_path=fpath,
                        line=lno,
                        kind=kind,
                        message=f"[{sev}] {msg}",
                        stuck_goal=goal_text,
                    )
                )
                i = j
            else:
                i += 1
        return diagnostics

    def audit_target(
        self,
        lake_target: str,
        lean_files: list[Path],
        theorems_to_check: list[str] | None = None,
        timeout_sec: int = 300,
    ) -> LeanAuditReport:
        """Build target with `--wfail`, scan forbidden tokens, and audit `#print axioms`."""
        forbidden = self.scan_forbidden_constructs(lean_files)
        proc = subprocess.run(
            ["lake", "--wfail", "build", lake_target],
            cwd=str(self.project_root),
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        build_ok = proc.returncode == 0
        diagnostics = self.parse_lean_errors(combined) if not build_ok else []
        for hit in forbidden:
            diagnostics.append(
                FailureDiagnostic(
                    file_path=hit["file"],
                    line=hit["line"],
                    kind="forbidden_construct",
                    message=f"Forbidden construct '{hit['token']}' found: {hit['snippet']}",
                )
            )

        axioms_ok: bool | None = None
        nonstandard: dict[str, list[str]] = {}
        if build_ok and theorems_to_check:
            snippet = f"import {lake_target}\n" + "\n".join(
                f"#print axioms {thm}" for thm in theorems_to_check
            )
            ax_proc = subprocess.run(
                ["lake", "env", "lean", "--stdin"],
                cwd=str(self.project_root),
                input=snippet,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            ax_out = (ax_proc.stdout or "") + "\n" + (ax_proc.stderr or "")
            axioms_ok = ax_proc.returncode == 0
            if not axioms_ok:
                diagnostics.extend(self.parse_lean_errors(ax_out))
            ax_re = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
            zero_ax_re = re.compile(r"'([^']+)' does not depend on any axioms")
            checked_names: set[str] = set()
            for m in ax_re.finditer(ax_out):
                thm_name = m.group(1)
                checked_names.add(thm_name)
                used = {a.strip() for a in m.group(2).split(",") if a.strip()}
                bad = sorted(used - ALLOWED_AXIOMS)
                if bad:
                    nonstandard[thm_name] = bad
                    axioms_ok = False
                    diagnostics.append(
                        FailureDiagnostic(
                            file_path=lake_target,
                            line=None,
                            kind="axiom_violation",
                            message=f"{thm_name} depends on nonstandard axioms: {bad}",
                        )
                    )
            for m in zero_ax_re.finditer(ax_out):
                checked_names.add(m.group(1))
            if axioms_ok and len(checked_names) < len(theorems_to_check):
                missing = [t for t in theorems_to_check if t not in checked_names]
                axioms_ok = False
                diagnostics.append(
                    FailureDiagnostic(
                        file_path=lake_target,
                        line=None,
                        kind="axiom_violation",
                        message=f"Axiom audit did not verify theorem(s): {missing}",
                    )
                )

        return LeanAuditReport(
            target=lake_target,
            build_ok=build_ok,
            forbidden_hits=forbidden,
            axioms_ok=axioms_ok,
            nonstandard_axioms=nonstandard,
            diagnostics=diagnostics,
            raw_output_tail=combined[-2000:],
        )

    def quick_triviality_check(
        self,
        lean_imports: list[str],
        lean_prop_statement: str,
        timeout_sec: int = 8,
    ) -> dict[str, Any]:
        """LeanConjecturer-style fast anti-triviality gate: reject statements killed instantly by simp/omega/aesop."""
        imp_block = "\n".join(f"import {imp}" for imp in lean_imports)
        tactics = ["simp", "omega", "decide", "aesop"]
        snippet = (
            f"{imp_block}\n"
            f"example : {lean_prop_statement} := by\n"
            f"  first | {' | '.join(tactics)}\n"
        )
        try:
            proc = subprocess.run(
                ["lake", "env", "lean", "--stdin"],
                cwd=str(self.project_root),
                input=snippet,
                capture_output=True,
                text=True,
                timeout=timeout_sec,
                check=False,
            )
            return {
                "checked": True,
                "is_trivial": proc.returncode == 0,
                "tactics_tested": tactics,
            }
        except (subprocess.TimeoutExpired, FileNotFoundError, OSError) as exc:
            return {
                "checked": False,
                "is_trivial": False,
                "reason": str(exc),
            }
