"""Domain Adapter 1 (Type I): Coxeter Type D_n Weak Bruhat Intervals.

Tests the simply-laced vs non-simply-laced dichotomy (Type A_n vs B_n vs D_n):
elements of W(D_n) are signed permutations of {+-1, ..., +-n} with an EVEN
number of negative entries.

Simple right generators:
  - s_0: (w_1, w_2, ...) -> (-w_2, -w_1, ...)  [right descent iff w_1 + w_2 < 0]
  - s_i (1 <= i <= n-1): swap w_i, w_{i+1}      [right descent iff w_i > w_{i+1}]
Poincare polynomial: W_{D_n}(q) = [n]_q * prod_{k=1}^{n-1} [2k]_q.
"""

from __future__ import annotations

import itertools
import random
from collections import deque
from functools import lru_cache
from typing import Any, Hashable, Iterable

from ..core.adapter import DomainAdapter, EvalResult, ProblemType
from ..plugins.polynomial import PolyMarginFunctions, PolyUtils, build_polynomial_primitives


SignedWord = tuple[int, ...]


def inv_signed(w: SignedWord) -> SignedWord:
    """Inverse of a signed permutation w in B_n / D_n."""
    n = len(w)
    out = [0] * n
    for i, val in enumerate(w, start=1):
        if val > 0:
            out[val - 1] = i
        else:
            out[-val - 1] = -i
    return tuple(out)


def coxeter_length_d(w: SignedWord) -> int:
    """Exact Coxeter length l_D(w) in W(D_n)."""
    n = len(w)
    total = 0
    for i in range(n):
        wi = w[i]
        for j in range(i + 1, n):
            wj = w[j]
            if wi > wj:
                total += 1
            if wi + wj < 0:
                total += 1
    return total


def right_descents_d(w: SignedWord) -> list[int]:
    """Return right Coxeter descent indices in {0, 1, ..., n-1}."""
    n = len(w)
    des: list[int] = []
    if n >= 2 and w[0] + w[1] < 0:
        des.append(0)
    for i in range(n - 1):
        if w[i] > w[i + 1]:
            des.append(i + 1)
    return des


def apply_s_right(w: SignedWord, idx: int) -> SignedWord:
    """Apply simple generator s_idx on the right (idx=0 is s_0, idx=1..n-1 is s_i)."""
    lst = list(w)
    if idx == 0:
        lst[0], lst[1] = -lst[1], -lst[0]
    else:
        i = idx - 1
        lst[i], lst[i + 1] = lst[i + 1], lst[i]
    return tuple(lst)


@lru_cache(maxsize=32)
def poincare_d(n: int) -> list[int]:
    """Poincare polynomial W_{D_n}(q) = [n]_q * prod_{k=1}^{n-1} [2k]_q."""
    if n <= 1:
        return [1]
    p = PolyUtils.q_int(n)
    for k in range(1, n):
        p = PolyUtils.mul(p, PolyUtils.q_int(2 * k))
    return p


def lower_interval_poly_d(w: SignedWord, max_nodes: int = 250_000) -> tuple[list[int], int]:
    """Compute exact rank generating polynomial F(Lambda_w, q) in W(D_n) via downward BFS."""
    top_len = coxeter_length_d(w)
    counts = [0] * (top_len + 1)
    visited: set[SignedWord] = {w}
    queue: deque[tuple[SignedWord, int]] = deque([(w, top_len)])
    counts[top_len] += 1

    while queue:
        u, d = queue.popleft()
        if len(visited) > max_nodes:
            break
        # s_0 descent
        if len(u) >= 2 and u[0] + u[1] < 0:
            v = (-u[1], -u[0]) + u[2:]
            if v not in visited:
                visited.add(v)
                counts[d - 1] += 1
                if d - 1 > 0:
                    queue.append((v, d - 1))
        # s_i descents
        for i in range(len(u) - 1):
            if u[i] > u[i + 1]:
                v = u[:i] + (u[i + 1], u[i]) + u[i + 2 :]
                if v not in visited:
                    visited.add(v)
                    counts[d - 1] += 1
                    if d - 1 > 0:
                        queue.append((v, d - 1))
    return PolyUtils.trim(counts), len(visited)


def random_d_involution(n: int, rng: random.Random) -> SignedWord:
    """Sample a random involution w = w^{-1} in W(D_n) (even number of negative entries)."""
    # Involutions in B_n consist of fixed points (+i or -i) and 2-cycles:
    #   positive 2-cycle: (i <-> j) with same sign (+i<->+j or -i<->-j),
    #   opposite 2-cycle: (i -> -j, j -> -i) (two negatives, preserves parity!).
    elems = list(range(1, n + 1))
    rng.shuffle(elems)
    out = [0] * n
    neg_count = 0
    fixed_positions: list[int] = []
    idx = 0
    while idx < n:
        if idx + 1 < n and rng.random() < 0.65:
            a, b = elems[idx], elems[idx + 1]
            if rng.random() < 0.5:
                out[a - 1] = b
                out[b - 1] = a
            else:
                out[a - 1] = -b
                out[b - 1] = -a
                neg_count += 2
            idx += 2
        else:
            a = elems[idx]
            sign = -1 if rng.random() < 0.4 else 1
            out[a - 1] = sign * a
            if sign < 0:
                neg_count += 1
            fixed_positions.append(a)
            idx += 1
    if neg_count % 2 != 0:
        if fixed_positions:
            a = rng.choice(fixed_positions)
            out[a - 1] = -out[a - 1]
        else:
            # Break one 2-cycle into two fixed points of opposite signs
            a, b = elems[0], elems[1]
            out[a - 1] = a
            out[b - 1] = -b
    return tuple(out)


class WeakBruhatTypeDAdapter(DomainAdapter):
    """DomainAdapter for Coxeter Type D_n weak Bruhat intervals (Problem 26(d))."""

    name = "weak_bruhat_type_d"
    problem_type = ProblemType.TYPE_I_CHARACTERIZATION
    description = (
        "Coxeter Type D_n (even-negative signed permutations) right weak Bruhat lower intervals "
        "Lambda_w = [e, w]_R. Investigates rank symmetry 26_D(a), divisibility by W_{D_n}(q) 26_D(b), "
        "cyclotomic product 26_D(c), and unimodality / rank-symmetric unimodality thresholds."
    )
    target_property_name = "IsRankSymmetricD"
    default_train_scales = (3, 4)
    default_holdout_scale = 5
    default_hunter_scales = (6, 7)

    def __init__(self, target_mode: str = "rank_symmetric") -> None:
        # target_mode in {"rank_symmetric", "cyclotomic", "divides_poincare", "unimodal"}
        self.target_mode = target_mode
        if target_mode == "cyclotomic":
            self.target_property_name = "IsCyclotomicProductD"
        elif target_mode == "divides_poincare":
            self.target_property_name = "DividesPoincareD"
        elif target_mode == "unimodal":
            self.target_property_name = "IsUnimodalD"
        else:
            self.target_property_name = "IsRankSymmetricD"

    def available_slices(self) -> list[str]:
        return ["full", "involution"]

    def enumerate(self, n: int) -> Iterable[SignedWord]:
        """Enumerate all 2^{n-1} n! elements of W(D_n)."""
        for perm in itertools.permutations(range(1, n + 1)):
            for signs in itertools.product((1, -1), repeat=n):
                if signs.count(-1) % 2 == 0:
                    yield tuple(s * x for s, x in zip(signs, perm))

    def sample(self, n: int, rng: random.Random, slice_name: str = "full") -> SignedWord:
        if slice_name == "involution":
            return random_d_involution(n, rng)
        perm = list(range(1, n + 1))
        rng.shuffle(perm)
        signs = [rng.choice((1, -1)) for _ in range(n)]
        if signs.count(-1) % 2 != 0:
            i = rng.randrange(n)
            signs[i] = -signs[i]
        return tuple(s * x for s, x in zip(signs, perm))

    def canonicalize(self, x: SignedWord) -> Hashable:
        """Canonical representative under {w, w^{-1}} and D_n diagram automorphism (flip sign of 1)."""
        inv_x = inv_signed(x)
        # Diagram automorphism alpha: negate value 1 and position 1 simultaneously
        def flip_one(w: SignedWord) -> SignedWord:
            lst = [(-v if abs(v) == 1 else v) for v in w]
            lst[0] = -lst[0]
            return tuple(lst)

        cands = [x, inv_x, flip_one(x), flip_one(inv_x)]
        return min(cands)

    def format_object(self, x: SignedWord) -> str:
        return "(" + ",".join(str(v) for v in x) + ")"

    def reduce(self, x: SignedWord) -> list[tuple[str, SignedWord]]:
        """1-step reductions: downward right weak Bruhat covers + delete largest |val|=n."""
        out: list[tuple[str, SignedWord]] = []
        for idx in right_descents_d(x):
            out.append((f"s_{idx}", apply_s_right(x, idx)))
        return out

    def compose(self, x: SignedWord, y: SignedWord) -> list[tuple[str, SignedWord]]:
        """Direct-sum style embedding of x into larger rank by appending shifted positive block y."""
        nx = len(x)
        if all(v > 0 for v in y):
            shifted = tuple(v + nx for v in y)
            return [("direct_sum_pos", x + shifted)]
        return []

    def mutate(self, x: SignedWord, rng: random.Random, slice_name: str = "full") -> SignedWord:
        n = len(x)
        if slice_name == "involution":
            # Conjugate by a random simple generator s_k (preserves involution & D_n parity!)
            if rng.random() < 0.75:
                k = rng.randrange(n)
                w = apply_s_right(x, k)
                # Left multiplication by s_k = inv(apply_s_right(inv(w), k))
                w = inv_signed(apply_s_right(inv_signed(w), k))
                return w
            return random_d_involution(n, rng)

        # Full-space local perturbation: apply 1 or 2 random simple generators s_k
        w = x
        steps = 1 if rng.random() < 0.7 else 2
        for _ in range(steps):
            k = rng.randrange(n)
            w = apply_s_right(w, k)
        return w

    def eval(self, x: SignedWord) -> EvalResult:
        n = len(x)
        poly, interval_size = lower_interval_poly_d(x)
        is_rs = PolyUtils.is_palindromic(poly)
        is_div = PolyUtils.divides(poly, poincare_d(n))
        is_cyc, cyc_factors = PolyUtils.is_cyclotomic_product(poly)
        uni_margin = PolyMarginFunctions.unimodality_margin(poly)
        lc_margin = PolyMarginFunctions.log_concavity_margin(poly)
        is_uni = uni_margin >= 0.0

        inv_x = inv_signed(x)
        is_inv = x == inv_x
        des_w = right_descents_d(x)
        des_inv = right_descents_d(inv_x)
        neg_cnt = sum(1 for v in x if v < 0)
        length = len(poly) - 1

        # Adjacent triple descents (Type-A-inspired local motifs)
        adj_pos_des = sum(
            1 for i in range(n - 2) if x[i] > x[i + 1] > x[i + 2]
        )
        adj_val_des = sum(
            1 for i in range(n - 2) if inv_x[i] > inv_x[i + 1] > inv_x[i + 2]
        )

        # Known baseline sufficient explanation for rank symmetry (for peeling!)
        covered: str | None = None
        if self.target_mode == "rank_symmetric":
            if is_inv:
                covered = "involution"
            elif length == 0:
                covered = "identity"
        elif self.target_mode == "unimodal":
            if length <= 2:
                covered = "trivial_length"

        sec = {
            "26D_a_rank_symmetric": is_rs,
            "26D_b_divides_poincare": is_div,
            "26D_c_cyclotomic": is_cyc,
            "unimodal": is_uni,
            "log_concave": lc_margin >= 0.0,
            "is_involution": is_inv,
        }
        target_map = {
            "rank_symmetric": is_rs,
            "cyclotomic": is_cyc,
            "divides_poincare": is_div,
            "unimodal": is_uni,
        }
        target_holds = target_map[self.target_mode]

        # Violation margin: unimodality margin by default (for hunting non-unimodal counterexamples!)
        margin = uni_margin
        if self.target_mode == "rank_symmetric":
            # When hunting RS non-unimodal counterexamples, focus on uni_margin for RS elements
            margin = uni_margin if is_rs else 10.0 + abs(PolyMarginFunctions.symmetry_margin(poly))

        phi2_k, phi2_q_neg1 = PolyUtils.phi2_quotient_eval_neg_one(poly)
        features = {
            "length": length,
            "interval_size": interval_size,
            "des_w": len(des_w),
            "des_inv": len(des_inv),
            "neg_count": neg_cnt,
            "has_s0_des_w": 0 in des_w,
            "has_s0_des_inv": 0 in des_inv,
            "is_involution": is_inv,
            "adj_pos_des": adj_pos_des,
            "adj_val_des": adj_val_des,
            "phi2_mult": phi2_k,
            "phi2_quot_neg1": phi2_q_neg1,
        }
        raw_vector = {
            "length": float(length),
            "neg_count": float(neg_cnt),
            "des_diff": float(abs(len(des_w) - len(des_inv))),
            "adj_des_diff": float(abs(adj_pos_des - adj_val_des)),
            "s0_des_diff": float(abs(int(0 in des_w) - int(0 in des_inv))),
            "q1_coeff": float(poly[1] if len(poly) > 1 else 0),
            "q2_coeff": float(poly[2] if len(poly) > 2 else 0),
            "q_top_m1": float(poly[-2] if len(poly) > 1 else 0),
            "q_top_m2": float(poly[-3] if len(poly) > 2 else 0),
            "p_neg1": float(PolyUtils.eval_at(poly, -1)),
            "phi2_quot_neg1": float(phi2_q_neg1),
        }
        descriptor = (
            n,
            "inv" if is_inv else ("rs" if is_rs else "asym"),
            min(4, neg_cnt // 2),
            min(5, length // max(1, n)),
        )
        return EvalResult(
            obj_id=self.format_object(x),
            scale=n,
            target_holds=target_holds,
            secondary_predicates=sec,
            poly=poly,
            score=float(interval_size),
            margin=margin,
            features=features,
            raw_vector=raw_vector,
            descriptor=descriptor,
            covered_by_known=covered,
            metadata={"cyc_factors": cyc_factors},
        )

    def extra_cegar_primitives(self):
        return build_polynomial_primitives(
            include_palindromic=(self.target_mode != "rank_symmetric")
        )
