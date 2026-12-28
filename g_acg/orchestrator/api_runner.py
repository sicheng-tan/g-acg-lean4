"""Zero-dependency OpenAI-compatible API runner for G-ACG & baselines (Path C).

Injects a transparent stdlib `agent()` backend (4 sandboxed Lean/file tools + exact
Token/Cache/USD ledger) into `workflow_runner.py` or `baselines/{naive_llm,syntax_self_play}.py`
without touching any v1.0-frozen core, guardrail, or workflow files.
"""
from __future__ import annotations

import argparse, ast, asyncio, json, os, re, sys, time, urllib.error, urllib.request
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
from g_acg.guardrails.lean_auditor import LeanAuditor

# USD per 1M tokens: (input_cache_miss, input_cache_hit, output)
PRICING = {
    "deepseek-flash": {"off_peak": (0.15, 0.003, 0.60), "peak": (0.30, 0.006, 1.20)},
    "deepseek-v4-pro": {"off_peak": (0.66, 0.022, 1.98), "peak": (1.32, 0.044, 3.96)},
}
SCRIPTS = {
    "g_acg": REPO_ROOT / "g_acg/orchestrator/workflow_runner.py",
    "naive_llm": REPO_ROOT / "baselines/naive_llm.py",
    "syntax_self_play": REPO_ROOT / "baselines/syntax_self_play.py",
}
_t = lambda n, d, p, r: {"type": "function", "function": {"name": n, "description": d, "parameters": {"type": "object", "properties": p, "required": r}}}
LEAN_TOOLS = [
    _t("read_file", "Read 1-indexed lines [start_line, end_line].", {"path": {"type": "string"}, "start_line": {"type": "integer"}, "end_line": {"type": "integer"}}, ["path"]),
    _t("write_file", "Create/overwrite a Lean file in the current run namespace.", {"path": {"type": "string"}, "content": {"type": "string"}}, ["path", "content"]),
    _t("edit_file", "Replace exact target text with replacement.", {"path": {"type": "string"}, "target": {"type": "string"}, "replacement": {"type": "string"}}, ["path", "target", "replacement"]),
    _t("run_lean_audit", "Run LeanAuditor (`lake --fail-fast --wfail build` + scan).", {"target_module": {"type": "string"}, "file_path": {"type": "string"}}, ["target_module", "file_path"]),
]

def _lean_root() -> Path:
    if env := os.environ.get("G_ACG_LEAN_PROJECT_ROOT"): return Path(env)
    return next((p for p in (REPO_ROOT, *REPO_ROOT.parents) if (p / "lakefile.lean").exists() or (p / "lakefile.toml").exists()), REPO_ROOT)

def extract_json(text: str) -> dict[str, Any]:
    s = (text or "").strip()
    m = re.search(r"```(?:json)?\s*(\{.*\})\s*```", s, re.S)
    s = m.group(1) if m else (s[s.find("{") : s.rfind("}") + 1] if not s.startswith("{") and "{" in s and "}" in s else s)
    return json.loads(s)

class UsageLedger:
    def __init__(self, pricing_tier: str = "off_peak") -> None:
        self.pricing_tier, self.t0 = pricing_tier, time.time()
        self.totals = dict(requests=0, tool_calls=0, prompt_tokens=0, cache_hit_tokens=0, cache_miss_tokens=0, completion_tokens=0, reasoning_tokens=0, estimated_usd=0.0)
        self.per_role: dict[str, dict[str, Any]] = {}

    def record(self, role: str, model: str, usage: dict[str, Any], tools_n: int = 0) -> None:
        pt = int(usage.get("prompt_tokens", 0))
        hit = int(usage.get("prompt_cache_hit_tokens", (usage.get("prompt_tokens_details") or {}).get("cached_tokens", 0)))
        miss, ct = max(0, pt - hit), int(usage.get("completion_tokens", 0))
        rt = int((usage.get("completion_tokens_details") or {}).get("reasoning_tokens", 0))
        p_miss, p_hit, p_out = PRICING.get(model, {}).get(self.pricing_tier, (0.0, 0.0, 0.0))
        usd = (miss * p_miss + hit * p_hit + ct * p_out) / 1e6
        for b in (self.totals, self.per_role.setdefault(role, {k: 0 for k in self.totals})):
            b["requests"] += 1; b["tool_calls"] += tools_n; b["prompt_tokens"] += pt
            b["cache_hit_tokens"] += hit; b["cache_miss_tokens"] += miss
            b["completion_tokens"] += ct; b["reasoning_tokens"] += rt; b["estimated_usd"] = round(b["estimated_usd"] + usd, 6)

    def summary(self, meta: dict[str, Any]) -> dict[str, Any]:
        return {**meta, "pricing_tier": self.pricing_tier, "wall_clock_sec": round(time.time() - self.t0, 2), "totals": self.totals, "per_role": self.per_role}

class OpenAICompatClient:
    def __init__(self, base_url: str, api_key: str, temperature: float | None = 0.2, seed: int | None = 42, timeout_sec: int = 300, max_tokens: int = 8192) -> None:
        self.url, self.api_key, self.temperature, self.seed, self.timeout_sec, self.max_tokens = base_url.rstrip("/") + "/chat/completions", api_key, temperature, seed, timeout_sec, max_tokens

    def chat(self, model: str, messages: list[dict[str, Any]], tools: list[dict[str, Any]] | None = None, json_mode: bool = False) -> dict[str, Any]:
        body: dict[str, Any] = {"model": model, "messages": messages, "max_tokens": self.max_tokens}
        if self.temperature is not None: body["temperature"] = self.temperature
        if self.seed is not None: body["seed"] = self.seed
        if tools: body["tools"] = tools
        elif json_mode: body["response_format"] = {"type": "json_object"}
        raw, headers = json.dumps(body).encode("utf-8"), {"Content-Type": "application/json", "Authorization": f"Bearer {self.api_key}"}
        for attempt in range(1, 5):
            try:
                with urllib.request.urlopen(urllib.request.Request(self.url, data=raw, headers=headers, method="POST"), timeout=self.timeout_sec) as r:
                    return json.loads(r.read().decode("utf-8"))
            except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError) as exc:
                code = getattr(exc, "code", None)
                if attempt < 4 and code in (None, 429, 500, 502, 503, 504): time.sleep(3.0 * attempt); continue
                detail = exc.read().decode("utf-8", "ignore")[:400] if isinstance(exc, urllib.error.HTTPError) else str(exc)
                raise RuntimeError(f"API error ({code}): {detail}") from exc
        raise RuntimeError("API retries exhausted")

def _exec_tool(name: str, args: dict[str, Any], allowed_dir: Path, lean_root: Path, auditor: LeanAuditor, allowed_prefix: str) -> str:
    try:
        if name in ("read_file", "write_file", "edit_file"):
            p = Path(args["path"]).resolve()
            in_own, in_ml = allowed_dir in (p, *p.parents), (lean_root / "Mathlib").resolve() in (p, *p.parents)
            if (name == "read_file" and not (in_own or in_ml)) or (name != "read_file" and not in_own):
                return f"ERROR: path blocked by isolation policy ({p})"
            if name == "read_file":
                lines = p.read_text(encoding="utf-8").splitlines()
                s, e = max(1, int(args.get("start_line", 1))), min(len(lines), int(args.get("end_line", len(lines))))
                return "\n".join(f"{i}: {lines[i-1]}" for i in range(s, e + 1))[:16000]
            if name == "write_file":
                p.parent.mkdir(parents=True, exist_ok=True); p.write_text(str(args["content"]), encoding="utf-8")
                return f"OK: wrote {len(str(args['content']))} chars to {p}"
            src = p.read_text(encoding="utf-8")
            if args["target"] not in src: return "ERROR: exact target text not found"
            p.write_text(src.replace(args["target"], args["replacement"]), encoding="utf-8")
            return f"OK: edited {p}"
        if name == "run_lean_audit":
            rep = auditor.audit_target(str(args["target_module"]), [Path(args["file_path"])], allowed_frontier_prefix=allowed_prefix)
            return json.dumps({"build_ok": rep.build_ok, "fully_certified": rep.fully_certified, "forbidden_hits": rep.forbidden_hits, "diagnostics": [d.to_dict() for d in rep.diagnostics[:12]]}, ensure_ascii=False)
        return f"ERROR: unknown tool {name}"
    except Exception as exc:
        return f"ERROR: {exc}"

def build_api_agent(client: OpenAICompatClient, ledger: UsageLedger, strong_model: str, fast_model: str, run_id: str, lean_root: Path, max_tool_turns: int = 15, lean_threads: int = 6):
    safe_run = re.sub(r"[^A-Za-z0-9_]", "_", str(run_id or "default"))
    allowed_dir, allowed_prefix = (lean_root / "Frontier" / "Runs" / f"Run_{safe_run}").resolve(), f"Frontier.Runs.Run_{safe_run}."
    auditor = LeanAuditor(project_root=lean_root, lean_threads=lean_threads)

    async def api_agent(*, prompt: str, schema: dict[str, Any] | None = None, role: str = "agent", model: str = "inherit", **_: Any) -> dict[str, Any]:
        mid = fast_model if model in ("flash", "flash_lite") else strong_model
        needs_tools = bool(schema and "file_path" in (schema.get("properties") or {}))
        schema_note = f"\n\nReturn ONLY one valid JSON object matching:\n{json.dumps(schema, ensure_ascii=False)}" if schema else ""
        sys_msg = "Rigorous math & Lean 4.35 agent. Use tools to write/verify Lean files, then end with the required JSON." if needs_tools else "Rigorous math discovery agent. Return ONLY valid JSON matching the schema."
        msgs: list[dict[str, Any]] = [{"role": "system", "content": sys_msg}, {"role": "user", "content": prompt + schema_note}]
        turns = max_tool_turns if needs_tools else 1
        for turn in range(turns):
            resp = await asyncio.to_thread(client.chat, mid, msgs, LEAN_TOOLS if (needs_tools and turn < turns - 1) else None, not needs_tools)
            msg, tcalls = resp["choices"][0]["message"], resp["choices"][0]["message"].get("tool_calls") or []
            ledger.record(role, mid, resp.get("usage") or {}, len(tcalls))
            if tcalls and needs_tools:
                msgs.append({k: msg[k] for k in ("role", "content", "tool_calls", "reasoning_content") if k in msg})
                for tc in tcalls:
                    try:
                        out = await asyncio.to_thread(_exec_tool, tc["function"]["name"], json.loads(tc["function"].get("arguments") or "{}"), allowed_dir, lean_root, auditor, allowed_prefix)
                    except Exception as exc:
                        out = f"ERROR: invalid tool arguments ({exc})"
                    msgs.append({"role": "tool", "tool_call_id": tc["id"], "content": out})
                continue
            try:
                return extract_json(msg.get("content") or "")
            except Exception:
                msgs.extend([{"role": "assistant", "content": msg.get("content") or ""}, {"role": "user", "content": "Output ONLY the raw valid JSON object matching the schema."}])
                fix = await asyncio.to_thread(client.chat, mid, msgs, None, True)
                ledger.record(role, mid, fix.get("usage") or {}, 0)
                return extract_json(fix["choices"][0]["message"].get("content") or "")
        raise RuntimeError(f"Tool loop exhausted without JSON output for role={role}")
    return api_agent

def run_script_via_api(script_key: str, wf_args: dict[str, Any], client: OpenAICompatClient, strong_model: str, fast_model: str, pricing_tier: str = "off_peak", max_tool_turns: int = 15) -> dict[str, Any]:
    script_path, lean_root = SCRIPTS[script_key], _lean_root()
    run_id = str(wf_args.setdefault("run_id", f"api_{script_key}_{wf_args.get('adapter', 'near_skolem')}_s{client.seed}"))
    wf_args.setdefault("isolate_lean_by_run_id", True)
    ledger = UsageLedger(pricing_tier)
    api_agent = build_api_agent(client, ledger, strong_model, fast_model, run_id, lean_root, max_tool_turns, int(wf_args.get("lean_threads", 6)))
    ns: dict[str, Any] = {"__name__": "__main__", "__file__": str(script_path), "args": wf_args, "agent": api_agent, "log": lambda m: print(f"[api] {m}", flush=True), "phase": lambda m: print(f"\n=== {m} ===", flush=True)}
    code = compile(script_path.read_text(encoding="utf-8"), str(script_path), "exec", flags=ast.PyCF_ALLOW_TOP_LEVEL_AWAIT)
    async def _run() -> None:
        if asyncio.iscoroutine(res := eval(code, ns)): await res
    asyncio.run(_run())
    usage = ledger.summary({"script": script_key, "base_url": client.url, "strong_model": strong_model, "fast_model": fast_model, "temperature": client.temperature, "seed": client.seed, "max_tool_turns": max_tool_turns})
    run_dir = Path(os.environ.get("G_ACG_RUNS_DIR", str(REPO_ROOT / "runs"))) / run_id
    run_dir.mkdir(parents=True, exist_ok=True); (run_dir / "api_usage.json").write_text(json.dumps(usage, indent=2, ensure_ascii=False), encoding="utf-8")
    if (sp := run_dir / "summary.json").exists():
        data = json.loads(sp.read_text(encoding="utf-8")); data["api_usage"] = usage
        sp.write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")
    return usage

def main() -> None:
    p = argparse.ArgumentParser(description="Run G-ACG or baselines via standard OpenAI-compatible API.")
    for f, kw in [("--script", dict(choices=tuple(SCRIPTS), default="g_acg")), ("--adapter", dict(default="near_skolem")), ("--ablation", dict(default="full")), ("--rounds", dict(type=int, default=2)), ("--run-id", dict(default=None)), ("--base-url", dict(default=os.environ.get("G_ACG_API_BASE", "https://api.deepseek.com/v1"))), ("--api-key", dict(default=os.environ.get("G_ACG_API_KEY") or os.environ.get("DEEPSEEK_API_KEY", ""))), ("--strong-model", dict(default=os.environ.get("G_ACG_STRONG_MODEL", "deepseek-flash"))), ("--fast-model", dict(default=os.environ.get("G_ACG_FAST_MODEL", "deepseek-flash"))), ("--pricing-tier", dict(choices=("off_peak", "peak"), default="off_peak")), ("--temperature", dict(type=float, default=0.2)), ("--seed", dict(type=int, default=42)), ("--max-tool-turns", dict(type=int, default=15)), ("--max-lean-retries", dict(type=int, default=4)), ("--no-execute-lean", dict(action="store_true"))]:
        p.add_argument(f, **kw)
    a = p.parse_args()
    if not a.api_key: raise SystemExit("Missing API key: set DEEPSEEK_API_KEY / G_ACG_API_KEY or pass --api-key.")
    wf_args = {"adapter": a.adapter, "ablation": a.ablation, "rounds": a.rounds, "execute_lean": not a.no_execute_lean, "max_lean_retries": a.max_lean_retries, "isolate_lean_by_run_id": True, **({"run_id": a.run_id} if a.run_id else {})}
    print(json.dumps(run_script_via_api(a.script, wf_args, OpenAICompatClient(a.base_url, a.api_key, None if a.temperature < 0 else a.temperature, a.seed), a.strong_model, a.fast_model, a.pricing_tier, a.max_tool_turns), indent=2, ensure_ascii=False))

if __name__ == "__main__":
    main()
