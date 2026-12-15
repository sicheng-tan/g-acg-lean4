"""Tool-Backed Mathlib API Search & Local Literature Corpus Grounding (Engineering Guardrail).

Replaces memory-only novelty checks:
  1. `MathlibSearcher`: searches a local Lean 4 / Mathlib checkout (via `repo_root` or
     `G_ACG_LEAN_PROJECT_ROOT`) for exact declarations before Formalizer writes code.
  2. `LocalCorpusSearcher`: searches local survey docs (`docs/` or `G_ACG_CORPUS_DIR`)
     and optional `sample_core/` manifests to ground Guide's Tier A-D novelty grading.
"""

from __future__ import annotations

import os
import subprocess
from pathlib import Path
from typing import Any


def _default_lean_root() -> Path:
    env = os.environ.get("G_ACG_LEAN_PROJECT_ROOT")
    if env:
        return Path(env)
    # If nested inside a mathlib4 checkout (e.g. mathlib4/Frontier/g-acg-lean4), auto-detect it.
    here = Path(__file__).resolve()
    for parent in here.parents:
        if (parent / "Mathlib").is_dir() and (parent / "lakefile.lean").exists():
            return parent
    return here.parents[2]


def _default_corpus_dir() -> Path:
    env = os.environ.get("G_ACG_CORPUS_DIR")
    if env:
        return Path(env)
    repo_root = Path(__file__).resolve().parents[2]
    docs_dir = repo_root / "docs"
    return docs_dir if docs_dir.is_dir() else repo_root


class MathlibSearcher:
    """Fast grep lookup for exact Mathlib declarations."""

    def __init__(self, repo_root: Path | None = None) -> None:
        self.repo_root = Path(repo_root) if repo_root is not None else _default_lean_root()
        self.mathlib_dir = self.repo_root / "Mathlib"

    def search_declarations(
        self,
        keywords: list[str],
        subdir: str | None = None,
        max_hits: int = 12,
    ) -> list[dict[str, Any]]:
        """Return matching `theorem`/`lemma`/`def`/`structure` lines in Mathlib."""
        target_dir = self.mathlib_dir / subdir if subdir else self.mathlib_dir
        if not target_dir.exists() or not keywords:
            return []
        hits: list[dict[str, Any]] = []
        seen: set[tuple[str, int]] = set()
        for kw in keywords[:4]:
            kw_clean = kw.strip()
            if len(kw_clean) < 3:
                continue
            pattern = rf"^\s*(public\s+)?(theorem|lemma|def|structure|abbrev)\s+[^\n]*{kw_clean}"
            proc = subprocess.run(
                ["grep", "-rnE", "--include=*.lean", "-m", "3", pattern, str(target_dir)],
                capture_output=True,
                text=True,
                timeout=15,
                check=False,
            )
            for line in (proc.stdout or "").splitlines():
                parts = line.split(":", 2)
                if len(parts) < 3:
                    continue
                fpath, lno_str, text = parts[0], parts[1], parts[2].strip()
                try:
                    lno = int(lno_str)
                except ValueError:
                    continue
                rel = str(Path(fpath).relative_to(self.repo_root))
                if (rel, lno) in seen:
                    continue
                seen.add((rel, lno))
                hits.append({"keyword": kw_clean, "file": rel, "line": lno, "decl": text[:160]})
                if len(hits) >= max_hits:
                    return hits
        return hits


class LocalCorpusSearcher:
    """Searches local research survey docs and optional `sample_core/` for novelty grounding."""

    def __init__(self, frontier_dir: Path | None = None) -> None:
        self.frontier_dir = Path(frontier_dir) if frontier_dir is not None else _default_corpus_dir()
        self.sample_core = self.frontier_dir / "sample_core"

    def search_literature(
        self,
        keywords: list[str],
        max_hits: int = 10,
    ) -> list[dict[str, Any]]:
        """Search local Frontier survey docs and sample_core manifest/papers."""
        hits: list[dict[str, Any]] = []
        seen: set[str] = set()

        # 1. Fast search over top-level Frontier markdown survey reports
        survey_files = [
            p
            for p in self.frontier_dir.glob("*.md")
            if not p.name.endswith("Zone.Identifier")
        ]
        for kw in keywords[:4]:
            kw_clean = kw.strip()
            if len(kw_clean) < 3:
                continue
            for sf in survey_files:
                try:
                    lines = sf.read_text(encoding="utf-8", errors="ignore").splitlines()
                except OSError:
                    continue
                for idx, ln in enumerate(lines, start=1):
                    if kw_clean.lower() in ln.lower():
                        key = f"{sf.name}:{idx}"
                        if key not in seen:
                            seen.add(key)
                            hits.append(
                                {
                                    "source": sf.name,
                                    "line": idx,
                                    "keyword": kw_clean,
                                    "snippet": ln.strip()[:200],
                                }
                            )
                            break
                if len(hits) >= max_hits:
                    return hits

        # 2. Fast title/abstract scan over sample_core/_manifest.jsonl (if present)
        manifest = self.sample_core / "_manifest.jsonl"
        if manifest.exists() and len(hits) < max_hits:
            for kw in keywords[:3]:
                kw_clean = kw.strip()
                if len(kw_clean) < 4:
                    continue
                proc = subprocess.run(
                    ["grep", "-in", "-m", "4", kw_clean, str(manifest)],
                    capture_output=True,
                    text=True,
                    timeout=10,
                    check=False,
                )
                for line in (proc.stdout or "").splitlines():
                    key = f"manifest:{line[:80]}"
                    if key not in seen:
                        seen.add(key)
                        hits.append(
                            {
                                "source": "sample_core/_manifest.jsonl",
                                "keyword": kw_clean,
                                "snippet": line.strip()[:220],
                            }
                        )
                    if len(hits) >= max_hits:
                        return hits
        return hits
