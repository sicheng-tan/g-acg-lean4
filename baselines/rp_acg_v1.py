"""Baseline 4: RP-ACG 1.0 Predecessor Wrapper.

Executes the exact `g_acg/orchestrator/workflow_runner.py` pipeline locked to the
`rp_acg_v1` preset defined in `g_acg/configs/ablations.json`:
  - ENABLED: Residual peeling, cross-scale holdout gate, CEGAR mining, basic failure feedback.
  - DISABLED: Stage 3.5 executable verifier, MAP-Elites margin hunter, AttributionProbe,
    Guide filter & literature grounding, Prove-or-Disprove split, static two-tier routing.

Invoke directly via Antigravity `run_workflow(ScriptPath="baselines/rp_acg_v1.py", Args={...})`
or equivalently via `workflow_runner.py` with `Args={"ablation": "rp_acg_v1", ...}`.
"""

from __future__ import annotations

from pathlib import Path

PKG_REPO_ROOT = (
    Path(__file__).resolve().parent.parent
    if "__file__" in globals()
    else Path.cwd().resolve()
)

# Force the RP-ACG 1.0 preset while preserving all other caller-provided Args
args = dict(args) if "args" in globals() and isinstance(args, dict) else {}
args["ablation"] = "rp_acg_v1"
if "run_id" not in args:
    args["run_id"] = f"baseline_rp_acg_v1_{args.get('adapter', 'peg_solitaire_tree')}"

_runner_path = PKG_REPO_ROOT / "g_acg" / "orchestrator" / "workflow_runner.py"
# Note: in Antigravity `run_workflow`, prefer passing `ScriptPath="g_acg/orchestrator/workflow_runner.py"`
# with `Args={"ablation": "rp_acg_v1", ...}` directly to preserve top-level `await` execution.
if __name__ == "__main__":
    print(
        "To run Baseline 4 (RP-ACG 1.0), invoke `g_acg/orchestrator/workflow_runner.py` "
        "with `Args={'ablation': 'rp_acg_v1', 'adapter': ..., 'rounds': ...}`, or test "
        "deterministic Stages 1-4 via:\n"
        "  python3 -m g_acg.cli --adapter peg_solitaire_tree --ablation rp_acg_v1"
    )
