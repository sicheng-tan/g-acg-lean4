"""Domain Adapter 4 (Type III, Extremal Gap): Tree Independence Polynomials.

Investigates the Alavi-Malde-Schwenk-Erdos (1987) unimodality conjecture and the
log-concavity boundary for independence polynomials I(T; x) = sum_{k>=0} i_k(T) x^k of trees:
  - Unimodality of I(T; x) for all trees remains a major open conjecture (AMSE 1987).
  - Log-concavity FAILS for trees starting at n = 26 (Kadrawi-Levit-Mandrescu-Tannenbaum 2023),
    while the continuous log-concavity cushion ratio shrinks monotonically across scales.

Cleanly demonstrates G-ACG's 3-layer separation:
  - Zero domain code in `core/`
  - Mounts `plugins/polynomial.py` (`PolyUtils`, `PolyMarginFunctions`) on demand
  - Supports Type III extremal gap optimization (MAP-Elites margin hunting + optional
    `plugins/program_evolver.py` constructive tree evolution at n = 20..30).
"""

from __future__ import annotations

import random
from typing import Any, Hashable, Iterable

from ..core.adapter import DomainAdapter, EvalResult, ProblemType
from ..plugins.polynomial import PolyMarginFunctions, PolyUtils
from .peg_solitaire_tree import (
    TreeEdges,
    canonical_tree_code,
    enumerate_unlabeled_trees,
    tree_adj,
)


def _poly_add(a: list[int], b: list[int]) -> list[int]:
    m = max(len(a), len(b))
    out = [0] * m
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return PolyUtils.trim(out)


def tree_independence_poly(n: int, edges: TreeEdges) -> list[int]:
    """Exact O(n^2) DP computing the independence polynomial I(T; x) of a tree."""
    if n <= 0:
        return [1]
    if n == 1:
        return [1, 1]
    adj = tree_adj(n, edges)

    # Iterative post-order traversal rooted at 0 to avoid recursion limits at large n
    parent = [-1] * n
    order: list[int] = [0]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)

    inc: list[list[int]] = [[0, 1] for _ in range(n)]  # x * prod_child exc[c]
    exc: list[list[int]] = [[1] for _ in range(n)]     # prod_child (inc[c] + exc[c])
    for u in reversed(order):
        p_in = [0, 1]
        p_ex = [1]
        for v in adj[u]:
            if v == parent[u]:
                continue
            p_in = PolyUtils.mul(p_in, exc[v])
            p_ex = PolyUtils.mul(p_ex, _poly_add(inc[v], exc[v]))
        inc[u] = p_in
        exc[u] = p_ex
    return _poly_add(inc[0], exc[0])


def normalized_lc_ratio(coeffs: list[int]) -> float:
    """min_{1 <= k < d} (c_k^2 - c_{k-1} c_{k+1}) / max(1, c_k^2); < 0 iff not log-concave."""
    if len(coeffs) < 3:
        return 1.0
    return min(
        (coeffs[k] * coeffs[k] - coeffs[k - 1] * coeffs[k + 1]) / max(1, coeffs[k] * coeffs[k])
        for k in range(1, len(coeffs) - 1)
    )


def _tree_diameter(n: int, adj: list[list[int]]) -> int:
    if n <= 1:
        return 0

    def farthest(start: int) -> tuple[int, int]:
        dist = [-1] * n
        dist[start] = 0
        q = [start]
        for u in q:
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        far = max(range(n), key=lambda i: dist[i])
        return far, dist[far]

    a, _ = farthest(0)
    _, diam = farthest(a)
    return diam


def _sample_tree_for_slice(n: int, rng: random.Random, slice_name: str) -> tuple[int, TreeEdges]:
    if n <= 2:
        return (n, ((0, 1),) if n == 2 else ())
    if slice_name == "broom_star":
        # Attach dense stars to a small central core (known extremal region for LC failure!)
        core_sz = rng.randint(1, max(1, min(4, n // 4)))
        edges: list[tuple[int, int]] = [(i, i + 1) for i in range(core_sz - 1)]
        nxt = core_sz
        hubs: list[int] = []
        num_hubs = rng.randint(2, max(2, min(6, (n - core_sz) // 2)))
        for _ in range(num_hubs):
            if nxt >= n:
                break
            attach_to = rng.randrange(core_sz)
            edges.append((attach_to, nxt))
            hubs.append(nxt)
            nxt += 1
        while nxt < n:
            target = rng.choice(hubs) if hubs else 0
            edges.append((target, nxt))
            nxt += 1
        return (n, tuple(sorted((min(u, v), max(u, v)) for u, v in edges)))

    if slice_name == "spider":
        num_legs = rng.randint(3, max(3, min(n - 1, 8)))
        edges = []
        nxt = 1
        leg_tips = []
        for _ in range(num_legs):
            if nxt >= n:
                break
            edges.append((0, nxt))
            leg_tips.append(nxt)
            nxt += 1
        while nxt < n:
            k = rng.randrange(len(leg_tips))
            edges.append((leg_tips[k], nxt))
            leg_tips[k] = nxt
            nxt += 1
        return (n, tuple(sorted((min(u, v), max(u, v)) for u, v in edges)))

    # Generic random tree via incremental attachment with mild preferential bias
    edges = []
    deg = [0] * n
    for v in range(1, n):
        if rng.random() < 0.35:
            # Preferential attachment to explore high-degree star-like clusters
            weights = [deg[u] + 1 for u in range(v)]
            parent = rng.choices(range(v), weights=weights, k=1)[0]
        else:
            parent = rng.randrange(v)
        edges.append((min(parent, v), max(parent, v)))
        deg[parent] += 1
        deg[v] += 1
    return (n, tuple(sorted(edges)))


class TreeIndependencePolyAdapter(DomainAdapter):
    """Type III Extremal Gap adapter for tree independence polynomials I(T; x)."""

    name = "tree_independence_poly"
    problem_type = ProblemType.TYPE_III_EXTREMAL_GAP
    description = (
        "Alavi-Malde-Schwenk-Erdos (1987) tree independence polynomial unimodality and "
        "log-concavity boundary. Computes exact I(T; x) = sum i_k(T) x^k via O(n^2) tree DP "
        "and minimizes the continuous log-concavity / unimodality cushion across tree families."
    )
    target_property_name = "IsLogConcaveTree"
    default_train_scales = (5, 6, 7)
    default_holdout_scale = 8
    default_hunter_scales = (14, 20)

    def __init__(self, target_mode: str = "log_concave") -> None:
        # target_mode in {"log_concave", "unimodal"}
        self.target_mode = target_mode
        self.target_property_name = (
            "IsUnimodalTree" if target_mode == "unimodal" else "IsLogConcaveTree"
        )

    def available_slices(self) -> list[str]:
        return ["full", "broom_star", "spider"]

    def enumerate(self, n: int) -> Iterable[tuple[int, TreeEdges]]:
        for edges in enumerate_unlabeled_trees(n):
            yield (n, edges)

    def sample(self, n: int, rng: random.Random, slice_name: str = "full") -> tuple[int, TreeEdges]:
        return _sample_tree_for_slice(n, rng, slice_name)

    def canonicalize(self, x: tuple[int, TreeEdges]) -> Hashable:
        n, edges = x
        return (n, canonical_tree_code(n, edges))

    def format_object(self, x: tuple[int, TreeEdges]) -> str:
        n, edges = x
        return f"Tree{n}:{canonical_tree_code(n, edges)}"

    def reduce(self, x: tuple[int, TreeEdges]) -> list[tuple[str, tuple[int, TreeEdges]]]:
        """Natural 1-step reductions: delete one leaf vertex and relabel 0..n-2."""
        n, edges = x
        if n <= 2:
            return []
        adj = tree_adj(n, edges)
        leaves = [v for v in range(n) if len(adj[v]) == 1]
        out: list[tuple[str, tuple[int, TreeEdges]]] = []
        seen: set[str] = set()
        for lf in leaves:
            remap = {}
            idx = 0
            for v in range(n):
                if v != lf:
                    remap[v] = idx
                    idx += 1
            new_edges = tuple(
                sorted(
                    (min(remap[u], remap[v]), max(remap[u], remap[v]))
                    for u, v in edges
                    if u != lf and v != lf
                )
            )
            code = canonical_tree_code(n - 1, new_edges)
            if code not in seen:
                seen.add(code)
                out.append((f"del_leaf({lf})", (n - 1, new_edges)))
        return out

    def mutate(
        self, x: tuple[int, TreeEdges], rng: random.Random, slice_name: str = "full"
    ) -> tuple[int, TreeEdges]:
        """Rewire one leaf (or move a small star branch) to another vertex."""
        n, edges = x
        if n <= 3:
            return x
        adj = tree_adj(n, edges)
        leaves = [v for v in range(n) if len(adj[v]) == 1]
        if not leaves:
            return x
        lf = rng.choice(leaves)
        old_nbr = adj[lf][0]
        candidates = [v for v in range(n) if v != lf and v != old_nbr]
        if not candidates:
            return x
        if slice_name == "broom_star" and rng.random() < 0.6:
            # Bias toward attaching to high-degree hubs to deepen LC dip
            weights = [len(adj[v]) ** 2 + 1 for v in candidates]
            new_nbr = rng.choices(candidates, weights=weights, k=1)[0]
        else:
            new_nbr = rng.choice(candidates)
        new_edges = [
            (u, v) for (u, v) in edges if not ((u == lf and v == old_nbr) or (v == lf and u == old_nbr))
        ]
        new_edges.append((min(lf, new_nbr), max(lf, new_nbr)))
        return (n, tuple(sorted(new_edges)))

    def eval(self, x: tuple[int, TreeEdges]) -> EvalResult:
        n, edges = x
        poly = tree_independence_poly(n, edges)
        lc_margin = PolyMarginFunctions.log_concavity_margin(poly)
        uni_margin = PolyMarginFunctions.unimodality_margin(poly)
        lc_ratio = normalized_lc_ratio(poly)
        is_lc = lc_margin >= 0.0
        is_uni = uni_margin >= 0.0
        alpha = len(poly) - 1  # independence number alpha(T)

        adj = tree_adj(n, edges)
        degs = [len(adj[v]) for v in range(n)]
        max_deg = max(degs) if degs else 0
        leaves = sum(1 for d in degs if d == 1)
        deg2 = sum(1 for d in degs if d == 2)
        branch_pts = sum(1 for d in degs if d >= 3)
        diam = _tree_diameter(n, adj)
        # Support vertices (vertices adjacent to at least one leaf)
        leaf_set = {v for v, d in enumerate(degs) if d == 1}
        support_leaf_counts = [
            sum(1 for u in adj[v] if u in leaf_set) for v in range(n) if v not in leaf_set
        ]
        max_pendant_cluster = max(support_leaf_counts, default=0)
        num_supports = sum(1 for c in support_leaf_counts if c > 0)

        covered: str | None = None
        if max_deg <= 2:
            covered = "path_claw_free_heilmann_lieb"
        elif diam <= 2:
            covered = "star_binomial"

        target_holds = is_uni if self.target_mode == "unimodal" else is_lc
        margin = uni_margin if self.target_mode == "unimodal" else lc_ratio

        features = {
            "n": n,
            "alpha": alpha,
            "max_deg": max_deg,
            "leaves": leaves,
            "deg2_count": deg2,
            "branch_points": branch_pts,
            "diameter": diam,
            "num_supports": num_supports,
            "max_pendant_cluster": max_pendant_cluster,
            "is_star": diam <= 2,
            "is_path": max_deg <= 2,
        }
        raw_vector = {
            "alpha_ratio": alpha / max(1, n),
            "leaf_ratio": leaves / max(1, n),
            "max_deg_ratio": max_deg / max(1, n),
            "branch_ratio": branch_pts / max(1, n),
            "pendant_cluster_ratio": max_pendant_cluster / max(1, n),
            "diam_ratio": diam / max(1, n),
            "lc_ratio": lc_ratio,
        }
        descriptor = (
            n,
            min(5, branch_pts),
            min(6, max_pendant_cluster),
            min(6, diam),
        )
        return EvalResult(
            obj_id=self.format_object(x),
            scale=n,
            target_holds=target_holds,
            secondary_predicates={
                "log_concave": is_lc,
                "unimodal": is_uni,
                "palindromic": PolyUtils.is_palindromic(poly),
            },
            poly=poly,
            score=round(lc_ratio, 6),
            margin=margin,
            features=features,
            raw_vector=raw_vector,
            descriptor=descriptor,
            covered_by_known=covered,
            metadata={"edges": [list(e) for e in edges], "lc_ratio": round(lc_ratio, 6)},
        )

    def domain_context_for_llm(self) -> str:
        return (
            f"Domain: {self.name} (Type III Extremal Gap — Alavi-Malde-Schwenk-Erdos 1987)\n"
            f"Target: {self.target_property_name} for independence polynomials I(T; x) = sum i_k(T) x^k of trees.\n"
            "Known baselines: paths/claw-free trees (Heilmann-Lieb) and stars (binomial) are log-concave & unimodal.\n"
            "Open frontier: proving log-concavity / unimodality for richer infinite tree classes (e.g. spiders, "
            "caterpillars, bounded-branching trees) in Lean 4, OR characterizing extremal tree constructions "
            "driving the log-concavity ratio c_k^2 - c_{k-1} c_{k+1} negative (known to occur for n >= 26)."
        )
