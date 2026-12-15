"""Optional Domain Plugin: Exact Integer Polynomials, Obstructions & Margin Helpers.

Kept strictly outside `core/` so that G-ACG's core methodology remains 100%
domain-agnostic for non-polynomial domains (graph theory, designs, number theory, etc.).
"""

from __future__ import annotations

import math
from typing import Callable

from ..core.adapter import EvalResult


class PolyUtils:
    """Exact integer polynomial utilities (c[i] = coeff of q^i)."""

    @staticmethod
    def trim(p: list[int]) -> list[int]:
        res = list(p)
        while len(res) > 1 and res[-1] == 0:
            res.pop()
        return res

    @staticmethod
    def degree(p: list[int]) -> int:
        p = PolyUtils.trim(p)
        return len(p) - 1

    @staticmethod
    def mul(a: list[int], b: list[int]) -> list[int]:
        out = [0] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            if ca == 0:
                continue
            for j, cb in enumerate(b):
                out[i + j] += ca * cb
        return PolyUtils.trim(out)

    @staticmethod
    def divmod_exact(num: list[int], den: list[int]) -> tuple[list[int], list[int]] | None:
        """Exact polynomial division over Z (requires den to be monic or exact divisor)."""
        num = PolyUtils.trim(num)
        den = PolyUtils.trim(den)
        if den == [0]:
            return None
        dn = len(num) - 1
        dd = len(den) - 1
        if dn < dd:
            return [0], num
        rem = list(num)
        quot = [0] * (dn - dd + 1)
        lead = den[-1]
        for i in range(dn - dd, -1, -1):
            c = rem[i + dd]
            if c % lead != 0:
                return None
            q = c // lead
            quot[i] = q
            if q != 0:
                for j in range(dd + 1):
                    rem[i + j] -= q * den[j]
        return PolyUtils.trim(quot), PolyUtils.trim(rem)

    @staticmethod
    def divides(den: list[int], num: list[int]) -> bool:
        res = PolyUtils.divmod_exact(num, den)
        return res is not None and res[1] == [0]

    @staticmethod
    def eval_at(p: list[int], x: int) -> int:
        acc = 0
        for c in reversed(p):
            acc = acc * x + c
        return acc

    @staticmethod
    def q_int(k: int) -> list[int]:
        return [1] * k if k > 0 else [0]

    @staticmethod
    def cyclotomic(d: int) -> list[int]:
        """Compute d-th cyclotomic polynomial Phi_d(q) via recursive Mobius division."""
        poly = [0] * (d + 1)
        poly[0] = -1
        poly[d] = 1
        for k in range(1, d):
            if d % k == 0:
                phi_k = PolyUtils.cyclotomic(k)
                res = PolyUtils.divmod_exact(poly, phi_k)
                assert res is not None and res[1] == [0]
                poly = res[0]
        return poly

    @staticmethod
    def is_palindromic(p: list[int]) -> bool:
        p = PolyUtils.trim(p)
        return p == list(reversed(p))

    @staticmethod
    def is_cyclotomic_product(p: list[int]) -> tuple[bool, dict[int, int]]:
        """Exact test whether monic p(q) = prod_{d >= 2} Phi_d(q)^{e_d}."""
        p = PolyUtils.trim(p)
        if not p or p[-1] != 1 or p[0] != 1:
            return False, {}
        rem = list(p)
        factors: dict[int, int] = {}
        max_d = max(2, 4 * (len(rem) + 1))
        for d in range(2, max_d + 1):
            if len(rem) == 1:
                break
            phi_d = PolyUtils.cyclotomic(d)
            if len(phi_d) > len(rem):
                continue
            cnt = 0
            while True:
                div = PolyUtils.divmod_exact(rem, phi_d)
                if div is not None and div[1] == [0]:
                    rem = div[0]
                    cnt += 1
                else:
                    break
            if cnt > 0:
                factors[d] = cnt
        return rem == [1], factors

    @staticmethod
    def prime_factors(n: int) -> list[int]:
        n = abs(n)
        if n <= 1:
            return []
        out: list[int] = []
        d = 2
        while d * d <= n:
            if n % d == 0:
                out.append(d)
                while n % d == 0:
                    n //= d
            d += 1 if d == 2 else 2
        if n > 1:
            out.append(n)
        return out

    @staticmethod
    def phi2_quotient_eval_neg_one(p: list[int]) -> tuple[int, int]:
        """Strip all (1+q) factors from p(q), returning (multiplicity_k, Q(-1))."""
        rem = PolyUtils.trim(p)
        phi2 = [1, 1]
        k = 0
        while len(rem) > 1:
            div = PolyUtils.divmod_exact(rem, phi2)
            if div is not None and div[1] == [0]:
                rem = div[0]
                k += 1
            else:
                break
        return k, PolyUtils.eval_at(rem, -1)


class PolyMarginFunctions:
    """Reusable continuous violation margins for rank/polynomial sequences (mu < 0 refutes)."""

    @staticmethod
    def unimodality_margin(coeffs: list[int]) -> float:
        """min_{i < j < k} (c_j - min(c_i, c_k)); strictly < 0 iff a strict valley exists."""
        n = len(coeffs)
        if n < 3:
            return 0.0
        pref_max = [0] * n
        suff_max = [0] * n
        cur = coeffs[0]
        for i in range(n):
            if coeffs[i] > cur:
                cur = coeffs[i]
            pref_max[i] = cur
        cur = coeffs[-1]
        for i in range(n - 1, -1, -1):
            if coeffs[i] > cur:
                cur = coeffs[i]
            suff_max[i] = cur
        worst = math.inf
        for j in range(1, n - 1):
            m = coeffs[j] - min(pref_max[j - 1], suff_max[j + 1])
            if m < worst:
                worst = m
        return float(worst) if worst != math.inf else 0.0

    @staticmethod
    def log_concavity_margin(coeffs: list[int]) -> float:
        """min_j (c_j^2 - c_{j-1} c_{j+1}); < 0 iff log-concavity fails."""
        if len(coeffs) < 3:
            return 0.0
        return float(
            min(
                coeffs[j] * coeffs[j] - coeffs[j - 1] * coeffs[j + 1]
                for j in range(1, len(coeffs) - 1)
            )
        )

    @staticmethod
    def symmetry_margin(coeffs: list[int]) -> float:
        """-sum |c_i - c_{d-i}|; 0 iff palindromic, < 0 otherwise."""
        d = len(coeffs) - 1
        return float(-sum(abs(coeffs[i] - coeffs[d - i]) for i in range((d + 1) // 2)))


def build_polynomial_primitives(
    include_palindromic: bool = True,
) -> list[tuple[str, str, Callable[[EvalResult], bool]]]:
    """Pluggable CEGAR obstruction primitives for polynomial-valued domains."""
    prims: list[tuple[str, str, Callable[[EvalResult], bool]]] = [
        (
            "poly_eval_neg_one_nonneg",
            "P(-1) >= 0",
            lambda ev: ev.poly is not None and PolyUtils.eval_at(ev.poly, -1) >= 0,
        ),
        (
            "poly_phi2_quotient_neg_one_nonneg",
            "(P / (1+q)^k)(-1) >= 0 (recursive Phi_2-quotient obstruction)",
            lambda ev: ev.poly is not None
            and PolyUtils.phi2_quotient_eval_neg_one(ev.poly)[1] >= 0,
        ),
        (
            "poly_prime_degree_obstruction",
            "max prime p | P(1) satisfies p <= deg(P) + 1",
            lambda ev: ev.poly is not None
            and max(PolyUtils.prime_factors(PolyUtils.eval_at(ev.poly, 1)), default=0)
            <= PolyUtils.degree(ev.poly) + 1,
        ),
    ]
    if include_palindromic:
        prims.append(
            (
                "poly_palindromic",
                "P(q) is palindromic",
                lambda ev: ev.poly is not None and PolyUtils.is_palindromic(ev.poly),
            )
        )
    return prims
