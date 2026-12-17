"""Dual-Track Zero-Trust Lean 4 Auditor & Failure Diagnostic Extractor (Upgrade #4)."""

from __future__ import annotations

import os
import re
import signal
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
MAX_ALLOWED_HEARTBEATS = 400_000


def _run_with_pgroup_timeout(
    cmd: list[str],
    cwd: str,
    timeout_sec: int,
    input_text: str | None = None,
    env: dict[str, str] | None = None,
) -> tuple[int, str, str, bool]:
    """Run subprocess in its own process group so timeouts cleanly kill all child `lean` workers."""
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        stdin=subprocess.PIPE if input_text is not None else None,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
        start_new_session=True,
    )
    try:
        out, err = proc.communicate(input=input_text, timeout=timeout_sec)
        return proc.returncode, out or "", err or "", False
    except subprocess.TimeoutExpired:
        try:
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = proc.communicate()
        return -1, out or "", err or "", True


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
    """Runs zero-trust Lean 4 static, build (`--wfail`), and axiom audits with resource guardrails."""

    def __init__(self, project_root: Path, lean_threads: int = 6) -> None:
        self.project_root = Path(project_root)
        env_threads = os.environ.get("G_ACG_LEAN_THREADS")
        self.lean_threads = max(1, int(env_threads)) if env_threads else max(1, int(lean_threads))

    def scan_forbidden_constructs(
        self,
        lean_files: list[Path],
        allowed_frontier_prefix: str | None = None,
    ) -> list[dict[str, Any]]:
        """Static audit rejecting sorry / admit / axiom / native_decide / unsafe / runaway maxHeartbeats,
        and (when `allowed_frontier_prefix` is set) rejecting cross-run `import Frontier.*` contamination.
        """
        pattern = re.compile(r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b")
        hb_pattern = re.compile(r"\bset_option\s+maxHeartbeats\s+(\d+)\b")
        import_re = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+(Frontier\.[A-Za-z0-9_.]+)")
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
                for hm in hb_pattern.finditer(code_part):
                    val = int(hm.group(1))
                    if val == 0 or val > MAX_ALLOWED_HEARTBEATS:
                        hits.append(
                            {
                                "file": str(path),
                                "line": lineno,
                                "token": f"set_option maxHeartbeats {val}",
                                "snippet": code_part.strip()[:120],
                            }
                        )
                if allowed_frontier_prefix is not None:
                    im = import_re.match(code_part)
                    if im:
                        imp_mod = im.group(1)
                        if not imp_mod.startswith(allowed_frontier_prefix):
                            hits.append(
                                {
                                    "file": str(path),
                                    "line": lineno,
                                    "token": f"cross_run_import:{imp_mod}",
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
        timeout_sec: int = 360,
        allowed_frontier_prefix: str | None = None,
    ) -> LeanAuditReport:
        """Build target with `--fail-fast --wfail`, scan forbidden tokens, and audit `#print axioms`."""
        forbidden = self.scan_forbidden_constructs(
            lean_files,
            allowed_frontier_prefix=allowed_frontier_prefix,
        )
        env = dict(os.environ)
        env["LEAN_NUM_THREADS"] = str(self.lean_threads)
        rc, out, err, timed_out = _run_with_pgroup_timeout(
            ["lake", "--fail-fast", "--wfail", "build", lake_target],
            cwd=str(self.project_root),
            timeout_sec=timeout_sec,
            env=env,
        )
        combined = out + "\n" + err
        build_ok = (rc == 0) and (not timed_out)
        diagnostics = self.parse_lean_errors(combined) if not build_ok else []
        if timed_out:
            diagnostics.append(
                FailureDiagnostic(
                    file_path=lake_target,
                    line=None,
                    kind="timeout",
                    message=f"lake build timed out after {timeout_sec}s (process group terminated)",
                )
            )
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
            ax_rc, ax_stdout, ax_stderr, ax_timed_out = _run_with_pgroup_timeout(
                ["lake", "env", "lean", "--stdin"],
                cwd=str(self.project_root),
                timeout_sec=120,
                input_text=snippet,
                env=env,
            )
            ax_out = ax_stdout + "\n" + ax_stderr
            axioms_ok = (ax_rc == 0) and (not ax_timed_out)
            if ax_timed_out:
                diagnostics.append(
                    FailureDiagnostic(
                        file_path=lake_target,
                        line=None,
                        kind="timeout",
                        message="Axiom check timed out after 120s (process group terminated)",
                    )
                )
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
