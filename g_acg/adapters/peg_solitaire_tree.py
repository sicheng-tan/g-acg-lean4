"""Domain Adapter 2 (Type I, Non-Permutation Graph Theory): Peg Solitaire on Trees.

Directly implements Problem #11 from Frontier/main.pdf (Beeler-Hoilman, DM 2011):
  "Which trees are solvable in graph peg solitaire?"

Zero polynomials, zero Coxeter groups: validates G-ACG's domain-agnostic kernel on
pure graph theory (exact unlabeled tree enumeration via AHU canonical forms, exact
bitmask memoized peg-solitaire solvability solver, leaf-pruning reductions, and
structural motif attribution).
"""

from __future__ import annotations

import random
from collections import deque
from functools import lru_cache
from typing import Any, Hashable, Iterable

from ..core.adapter import DomainAdapter, EvalResult, ProblemType


TreeEdges = tuple[tuple[int, int], ...]


def tree_adj(n: int, edges: TreeEdges) -> list[list[int]]:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def tree_centers(n: int, adj: list[list[int]]) -> list[int]:
    """Return 1 or 2 center vertices of a tree via iterative leaf stripping."""
    if n <= 2:
        return list(range(n))
    deg = [len(adj[i]) for i in range(n)]
    leaves = [i for i in range(n) if deg[i] <= 1]
    remaining = n
    while remaining > 2:
        remaining -= len(leaves)
        nxt: list[int] = []
        for u in leaves:
            deg[u] = 0
            for v in adj[u]:
                if deg[v] > 0:
                    deg[v] -= 1
                    if deg[v] == 1:
                        nxt.append(v)
        leaves = nxt
    return sorted(leaves)


def ahu_rooted_code(root: int, adj: list[list[int]]) -> str:
    """AHU canonical string encoding of a rooted tree."""

    def dfs(u: int, parent: int) -> str:
        subs = sorted(dfs(v, u) for v in adj[u] if v != parent)
        return "(" + "".join(subs) + ")"

    return dfs(root, -1)


def canonical_tree_code(n: int, edges: TreeEdges) -> str:
    """Isomorphism-invariant canonical encoding of an unrooted tree."""
    adj = tree_adj(n, edges)
    centers = tree_centers(n, adj)
    return min(ahu_rooted_code(c, adj) for c in centers)


@lru_cache(maxsize=16)
def enumerate_unlabeled_trees(n: int) -> list[TreeEdges]:
    """Generate all non-isomorphic unlabeled trees on n vertices (n >= 1)."""
    if n <= 1:
        return [()]
    if n == 2:
        return [((0, 1),)]
    prev_trees = enumerate_unlabeled_trees(n - 1)
    seen: dict[str, TreeEdges] = {}
    new_v = n - 1
    for edges in prev_trees:
        for attach in range(n - 1):
            cand = tuple(sorted(edges + ((attach, new_v),)))
            code = canonical_tree_code(n, cand)
            if code not in seen:
                seen[code] = cand
    return [seen[k] for k in sorted(seen)]


def peg_solitaire_tree_stats(n: int, edges: TreeEdges) -> dict[str, Any]:
    """Exact bitmask DP solving graph peg solitaire on tree T.

    Returns:
      - min_pegs_overall: minimum final pegs over all single starting holes s in V(T)
      - solvable: bool (min_pegs_overall == 1)
      - freely_solvable: bool (every starting hole s can reach 1 peg)
      - solvable_holes: count of starting holes s that can reach 1 peg
    """
    adj = tree_adj(n, edges)
    # Precompute all valid jump triples (x, y, z) where xy, yz in E(T) and x != z
    jumps: list[tuple[int, int, int]] = []
    for y in range(n):
        nbrs = adj[y]
        for i in range(len(nbrs)):
            for j in range(len(nbrs)):
                if i != j:
                    jumps.append((nbrs[i], y, nbrs[j]))

    # Memoize min remaining pegs reachable from a peg-bitmask
    memo: dict[int, int] = {}

    def min_pegs_from(mask: int) -> int:
        if mask in memo:
            return memo[mask]
        best = mask.bit_count()
        if best <= 1:
            memo[mask] = best
            return best
        for x, y, z in jumps:
            bx = 1 << x
            by = 1 << y
            bz = 1 << z
            if (mask & bx) and (mask & by) and not (mask & bz):
                nxt = (mask ^ bx ^ by) | bz
                val = min_pegs_from(nxt)
                if val < best:
                    best = val
                    if best == 1:
                        break
        memo[mask] = best
        return best

    full_mask = (1 << n) - 1
    per_hole = [min_pegs_from(full_mask ^ (1 << s)) for s in range(n)]
    min_overall = min(per_hole)
    solvable_holes = sum(1 for v in per_hole if v == 1)
    return {
        "min_pegs_overall": min_overall,
        "solvable": min_overall == 1,
        "freely_solvable": solvable_holes == n,
        "solvable_holes": solvable_holes,
    }


def tree_diameter(n: int, adj: list[list[int]]) -> int:
    def bfs(start: int) -> tuple[int, int]:
        dist = [-1] * n
        dist[start] = 0
        q: deque[int] = deque([start])
        far = start
        while q:
            u = q.popleft()
            far = u
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        return far, dist[far]

    u, _ = bfs(0)
    _, diam = bfs(u)
    return diam


class PegSolitaireTreeAdapter(DomainAdapter):
    """DomainAdapter for Problem #11 (Beeler-Hoilman 2011): Peg Solitaire on Trees."""

    name = "peg_solitaire_tree"
    problem_type = ProblemType.TYPE_I_CHARACTERIZATION
    description = (
        "Peg solitaire solvability on unlabeled trees T of order n (main.pdf Problem #11, "
        "Beeler-Hoilman 2011). Pure graph-theoretic characterization without polynomials."
    )
    target_property_name = "IsPegSolvableTree"
    default_train_scales = (4, 5, 6, 7)
    default_holdout_scale = 8
    default_hunter_scales = (9, 10)

    def available_slices(self) -> list[str]:
        return ["full", "spider", "caterpillar"]

    def enumerate(self, n: int) -> Iterable[tuple[int, TreeEdges]]:
        for edges in enumerate_unlabeled_trees(n):
            yield (n, edges)

    def sample(
        self, n: int, rng: random.Random, slice_name: str = "full"
    ) -> tuple[int, TreeEdges]:
        if slice_name == "spider":
            # Random spider: 1 center + k legs of random lengths summing to n-1
            legs = rng.randint(3, max(3, min(n - 1, 5)))
            lengths = [1] * legs
            for _ in range(n - 1 - legs):
                lengths[rng.randrange(legs)] += 1
            edges: list[tuple[int, int]] = []
            nxt = 1
            for L in lengths:
                prev = 0
                for _ in range(L):
                    edges.append((min(prev, nxt), max(prev, nxt)))
                    prev = nxt
                    nxt += 1
            return (n, tuple(sorted(edges)))

        if slice_name == "caterpillar":
            spine = rng.randint(2, max(2, n - 1))
            edges = [(i, i + 1) for i in range(spine - 1)]
            for v in range(spine, n):
                u = rng.randrange(spine)
                edges.append((u, v))
            return (n, tuple(sorted(edges)))

        # Random Prüfer-style growing tree
        edges = []
        for v in range(1, n):
            u = rng.randrange(v)
            edges.append((u, v))
        return (n, tuple(sorted(edges)))

    def canonicalize(self, x: tuple[int, TreeEdges]) -> Hashable:
        n, edges = x
        return (n, canonical_tree_code(n, edges))

    def format_object(self, x: tuple[int, TreeEdges]) -> str:
        n, edges = x
        return f"T{n}:{canonical_tree_code(n, edges)}"

    def reduce(self, x: tuple[int, TreeEdges]) -> list[tuple[str, tuple[int, TreeEdges]]]:
        """1-step reductions: prune each distinct leaf."""
        n, edges = x
        if n <= 2:
            return []
        adj = tree_adj(n, edges)
        leaves = [u for u in range(n) if len(adj[u]) == 1]
        seen: set[str] = set()
        out: list[tuple[str, tuple[int, TreeEdges]]] = []
        for leaf in leaves:
            # Relabel vertices 0..n-2 skipping leaf
            remap = {}
            idx = 0
            for v in range(n):
                if v != leaf:
                    remap[v] = idx
                    idx += 1
            new_edges = tuple(
                sorted(
                    (min(remap[u], remap[v]), max(remap[u], remap[v]))
                    for u, v in edges
                    if u != leaf and v != leaf
                )
            )
            code = canonical_tree_code(n - 1, new_edges)
            if code not in seen:
                seen.add(code)
                out.append((f"prune_leaf_{leaf}", (n - 1, new_edges)))
        return out

    def compose(
        self, x: tuple[int, TreeEdges], y: tuple[int, TreeEdges]
    ) -> list[tuple[str, tuple[int, TreeEdges]]]:
        """Connect center of x to center of y by a bridge edge."""
        nx, ex = x
        ny, ey = y
        cx = tree_centers(nx, tree_adj(nx, ex))[0]
        cy = tree_centers(ny, tree_adj(ny, ey))[0]
        shifted_y = tuple((u + nx, v + nx) for u, v in ey)
        bridge = (cx, cy + nx)
        return [("center_join", (nx + ny, tuple(sorted(ex + shifted_y + (bridge,)))))]

    def mutate(
        self, x: tuple[int, TreeEdges], rng: random.Random, slice_name: str = "full"
    ) -> tuple[int, TreeEdges]:
        """Re-attach a random leaf to a different vertex (preserves tree connectivity)."""
        n, edges = x
        if n <= 3:
            return x
        adj = tree_adj(n, edges)
        leaves = [u for u in range(n) if len(adj[u]) == 1]
        leaf = rng.choice(leaves)
        old_nbr = adj[leaf][0]
        targets = [v for v in range(n) if v != leaf and v != old_nbr]
        if not targets:
            return x
        new_nbr = rng.choice(targets)
        new_edges = [
            e for e in edges if e != (min(leaf, old_nbr), max(leaf, old_nbr))
        ]
        new_edges.append((min(leaf, new_nbr), max(leaf, new_nbr)))
        return (n, tuple(sorted(new_edges)))

    def eval(self, x: tuple[int, TreeEdges]) -> EvalResult:
        n, edges = x
        adj = tree_adj(n, edges)
        degs = [len(adj[i]) for i in range(n)]
        leaves = sum(1 for d in degs if d == 1)
        max_deg = max(degs) if degs else 0
        deg2_cnt = sum(1 for d in degs if d == 2)
        branch_pts = sum(1 for d in degs if d >= 3)
        diam = tree_diameter(n, adj)
        is_path = max_deg <= 2
        is_star = max_deg == n - 1
        is_spider = branch_pts <= 1
        is_double_star = diam == 3

        # Leaf-neighbors (support vertices) & max leaves attached to one support vertex
        leaf_children = [sum(1 for v in adj[u] if degs[v] == 1) for u in range(n)]
        max_leaf_cluster = max(leaf_children) if leaf_children else 0
        support_cnt = sum(1 for c in leaf_children if c > 0)

        # Caterpillar test: deleting all leaves leaves a path (max degree <= 2)
        non_leaves = {u for u in range(n) if degs[u] > 1}
        spine_max_deg = max(
            (sum(1 for v in adj[u] if v in non_leaves) for u in non_leaves),
            default=0,
        )
        is_caterpillar = spine_max_deg <= 2

        stats = peg_solitaire_tree_stats(n, edges)
        solvable = stats["solvable"]
        min_pegs = stats["min_pegs_overall"]

        # Known baseline sufficient theorems from Beeler-Hoilman (2011) for peeling!
        covered: str | None = None
        if solvable:
            if is_path and (n % 2 == 0 or n == 3):
                covered = "beeler_hoilman_path"
            elif is_double_star:
                # Double star D(a, b) is solvable iff |a - b| <= 1
                centers = [u for u in range(n) if degs[u] > 1]
                if len(centers) == 2 and abs(leaf_children[centers[0]] - leaf_children[centers[1]]) <= 1:
                    covered = "double_star_balanced"

        # Continuous violation margin for hunting "almost solvable / hardest unsolvable" trees
        # Here margin < 0 means unsolvable (larger negative = harder unsolvable tree)
        margin = float(1 - min_pegs)

        features = {
            "n": n,
            "leaves": leaves,
            "max_deg": max_deg,
            "diameter": diam,
            "deg2_count": deg2_cnt,
            "branch_points": branch_pts,
            "support_count": support_cnt,
            "max_leaf_cluster": max_leaf_cluster,
            "is_path": is_path,
            "is_star": is_star,
            "is_spider": is_spider,
            "is_caterpillar": is_caterpillar,
            "is_double_star": is_double_star,
            "n_minus_leaves": n - leaves,
            "leaf_excess": max_leaf_cluster - (n - max_leaf_cluster),
        }
        raw_vector = {
            "leaves_ratio": leaves / max(1, n),
            "max_deg": float(max_deg),
            "diameter": float(diam),
            "deg2_count": float(deg2_cnt),
            "branch_points": float(branch_pts),
            "support_count": float(support_cnt),
            "max_leaf_cluster": float(max_leaf_cluster),
            "max_leaf_cluster_ratio": max_leaf_cluster / max(1, leaves),
            "n_even": float(n % 2 == 0),
            "leaves_minus_internal": float(leaves - (n - leaves)),
            "leaf_excess": float(max_leaf_cluster - (n - max_leaf_cluster)),
        }
        descriptor = (
            n,
            min(4, branch_pts),
            min(5, diam),
            "cat" if is_caterpillar else "noncat",
        )
        return EvalResult(
            obj_id=self.format_object(x),
            scale=n,
            target_holds=solvable,
            secondary_predicates={
                "solvable": solvable,
                "freely_solvable": stats["freely_solvable"],
                "distance_2_solvable_bound": min_pegs <= 2,
            },
            poly=None,
            score=float(min_pegs),
            margin=margin,
            features=features,
            raw_vector=raw_vector,
            descriptor=descriptor,
            covered_by_known=covered,
            metadata={"solvable_holes": stats["solvable_holes"], "edges": list(edges)},
        )
