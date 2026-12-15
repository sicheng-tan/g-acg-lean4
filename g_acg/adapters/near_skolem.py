"""Domain Adapter 3 (Type II Existence Spectrum): Near-Skolem Sequences with 3 Hooks.

Implements Problem #29 from Frontier/main.pdf (Silvesan-Shalaby, DCC 2012):
  "Does an m-near Skolem sequence of order 2m-1 with three hooks at positions m, 2m, 3m
   exist for every m >= 4?"

A valid sequence N = (n_1, ..., n_{4m-1}) satisfies:
  1. Each difference k in {1, ..., 2m-1} \\ {m} appears exactly twice;
  2. If n_i = n_j = k (i < j), then j - i = k;
  3. Hook positions n_m = n_{2m} = n_{3m} = 0 (all other entries nonzero).

Ground truth from main.pdf p. 61:
  - m = 2, 3: 0 solutions (impossible)
  - m = 4, 5, 6, 7: 8, 92, 2352, 76464 solutions (exact counts!)
  - Known theorem (Silvesan-Shalaby Thm 3.1): m == 2 (mod 4), m >= 6 exists.
  - Open spectrum: general constructive proof for m == 0, 1, 3 (mod 4).
"""

from __future__ import annotations

import random
from typing import Any, Hashable, Iterable

from ..core.adapter import DomainAdapter, EvalResult, ProblemType


def near_skolem_validate(m: int, seq: list[int] | tuple[int, ...]) -> tuple[bool, int, dict[str, Any]]:
    """Validate candidate sequence for 3-hook near-Skolem at parameter m.

    Returns (is_valid, violation_count, details).
    """
    L = 4 * m - 1
    if len(seq) != L:
        return False, L, {"reason": f"wrong length {len(seq)} != {L}"}
    hooks = {m - 1, 2 * m - 1, 3 * m - 1}
    violations = 0
    for h in hooks:
        if seq[h] != 0:
            violations += 1
    pos_map: dict[int, list[int]] = {}
    for idx, val in enumerate(seq):
        if idx in hooks:
            continue
        if val <= 0 or val > 2 * m - 1 or val == m:
            violations += 1
        else:
            pos_map.setdefault(val, []).append(idx)

    needed = [k for k in range(1, 2 * m) if k != m]
    missing = 0
    bad_diff = 0
    for k in needed:
        ps = pos_map.get(k, [])
        if len(ps) != 2:
            missing += 1
            violations += 1
        elif ps[1] - ps[0] != k:
            bad_diff += 1
            violations += 1

    return violations == 0, violations, {
        "m": m,
        "length": L,
        "missing_diffs": missing,
        "bad_diffs": bad_diff,
        "violations": violations,
    }


def solve_near_skolem_backtrack(
    m: int,
    count_all: bool = False,
    max_solutions: int = 1,
) -> tuple[int, tuple[int, ...] | None]:
    """Exact backtracking solver placing differences from largest to smallest (2m-1 down to 1)."""
    if m < 2:
        return 0, None
    L = 4 * m - 1
    arr = [0] * L
    used = [False] * L
    for h in (m - 1, 2 * m - 1, 3 * m - 1):
        used[h] = True
    diffs = [k for k in range(2 * m - 1, 0, -1) if k != m]
    sol_count = 0
    first_sol: tuple[int, ...] | None = None

    def dfs(d_idx: int) -> bool:
        nonlocal sol_count, first_sol
        if d_idx == len(diffs):
            sol_count += 1
            if first_sol is None:
                first_sol = tuple(arr)
            return (not count_all) and sol_count >= max_solutions
        k = diffs[d_idx]
        limit = L - k
        for i in range(limit):
            if not used[i] and not used[i + k]:
                used[i] = used[i + k] = True
                arr[i] = arr[i + k] = k
                if dfs(d_idx + 1):
                    return True
                used[i] = used[i + k] = False
                arr[i] = arr[i + k] = 0
        return False

    dfs(0)
    return sol_count, first_sol


def greedy_near_skolem_sample(m: int, rng: random.Random) -> tuple[int, tuple[int, ...]]:
    """Construct a randomized partial placement (for margin-guided local search at scale m)."""
    L = 4 * m - 1
    arr = [0] * L
    used = [False] * L
    for h in (m - 1, 2 * m - 1, 3 * m - 1):
        used[h] = True
    diffs = [k for k in range(2 * m - 1, 0, -1) if k != m]
    # Place largest differences first with slight random tie-breaking
    for k in diffs:
        slots = [i for i in range(L - k) if not used[i] and not used[i + k]]
        if slots:
            i = rng.choice(slots)
            used[i] = used[i + k] = True
            arr[i] = arr[i + k] = k
    return (m, tuple(arr))


class NearSkolemAdapter(DomainAdapter):
    """DomainAdapter for Problem #29 (Type II Existence Spectrum): 3-hook Near-Skolem Sequences."""

    name = "near_skolem"
    problem_type = ProblemType.TYPE_II_EXISTENCE_SPECTRUM
    description = (
        "Existence spectrum of order-(2m-1) m-near Skolem sequences with three hooks at positions "
        "(m, 2m, 3m) (main.pdf Problem #29, Silvesan-Shalaby DCC 2012). "
        "Known theorem covers m == 2 (mod 4), m >= 6; open spectrum is general explicit constructions "
        "for m == 0, 1, 3 (mod 4) (m >= 4)."
    )
    target_property_name = "ExistsNearSkolemThreeHooks"
    default_train_scales = (2, 3, 4, 5, 6)
    default_holdout_scale = 7
    default_hunter_scales = (8, 9, 10)

    def available_slices(self) -> list[str]:
        return ["full"]

    def enumerate(self, n: int) -> Iterable[tuple[int, tuple[int, ...] | None]]:
        """Type II spectrum object at parameter m=n: exact existence check & witness."""
        _, witness = solve_near_skolem_backtrack(n, count_all=False, max_solutions=1)
        yield (n, witness)

    def sample(
        self, n: int, rng: random.Random, slice_name: str = "full"
    ) -> tuple[int, tuple[int, ...]]:
        return greedy_near_skolem_sample(n, rng)

    def canonicalize(self, x: tuple[int, tuple[int, ...] | None]) -> Hashable:
        m, seq = x
        if seq is None:
            return (m, None)
        rev = tuple(reversed(seq))
        return (m, min(seq, rev))

    def format_object(self, x: tuple[int, tuple[int, ...] | None]) -> str:
        m, seq = x
        if seq is None:
            return f"NearSkolem(m={m}, NONE)"
        preview = ",".join(str(v) for v in seq[:15])
        suffix = "..." if len(seq) > 15 else ""
        return f"NearSkolem(m={m}, [{preview}{suffix}])"

    def reduce(self, x: tuple[int, tuple[int, ...] | None]) -> list[tuple[str, Any]]:
        m, _ = x
        if m <= 2:
            return []
        _, w_prev = solve_near_skolem_backtrack(m - 1, count_all=False, max_solutions=1)
        return [("step_m_minus_1", (m - 1, w_prev))]

    def mutate(
        self, x: tuple[int, tuple[int, ...] | None], rng: random.Random, slice_name: str = "full"
    ) -> tuple[int, tuple[int, ...]]:
        m, seq = x
        if seq is None or rng.random() < 0.3:
            return greedy_near_skolem_sample(m, rng)
        # Rip out 2-3 random differences and greedily re-place missing ones
        arr = list(seq)
        L = 4 * m - 1
        hooks = {m - 1, 2 * m - 1, 3 * m - 1}
        present = sorted({v for idx, v in enumerate(arr) if idx not in hooks and v > 0})
        rip_cnt = min(len(present), rng.randint(2, 4))
        for k in rng.sample(present, rip_cnt):
            for idx in range(L):
                if arr[idx] == k:
                    arr[idx] = 0
        used = [(idx in hooks or arr[idx] != 0) for idx in range(L)]
        still_present = {v for idx, v in enumerate(arr) if idx not in hooks and v > 0}
        missing = [k for k in range(2 * m - 1, 0, -1) if k != m and k not in still_present]
        rng.shuffle(missing)
        missing.sort(reverse=True)
        for k in missing:
            slots = [i for i in range(L - k) if not used[i] and not used[i + k]]
            if slots:
                i = rng.choice(slots)
                used[i] = used[i + k] = True
                arr[i] = arr[i + k] = k
        return (m, tuple(arr))

    def eval(self, x: tuple[int, tuple[int, ...] | None]) -> EvalResult:
        m, seq = x
        if seq is None:
            valid, violations, details = False, 2 * m - 2, {"missing_diffs": 2 * m - 2}
        else:
            valid, violations, details = near_skolem_validate(m, seq)

        # Silvesan-Shalaby (2012, Thm 3.1) baseline coverage: m == 2 (mod 4), m >= 6
        covered: str | None = None
        if valid and m >= 6 and m % 4 == 2:
            covered = "silvesan_shalaby_thm31_mod4_eq_2"

        # Arithmetic parity check from main.pdf p. 61: sum(a_k) = 3m^2 - 3m is always integer
        pos_sum_divisible = ((8 * m * m - 8 * m - ((2 * m - 1) * (2 * m) // 2 - m)) % 2) == 0

        # Margin: negative violations for partial sequences (0 = valid construction found!)
        margin = float(-violations)
        features = {
            "m": m,
            "m_mod_4": m % 4,
            "m_mod_8": m % 8,
            "m_ge_4": m >= 4,
            "length": 4 * m - 1,
            "num_diffs": 2 * m - 2,
            "pos_sum_divisible": pos_sum_divisible,
        }
        raw_vector = {
            "m": float(m),
            "m_mod_4": float(m % 4),
            "m_mod_8": float(m % 8),
            "m_ge_4": float(m >= 4),
        }
        descriptor = (m, m % 4, min(5, violations))
        return EvalResult(
            obj_id=self.format_object(x),
            scale=m,
            target_holds=valid,
            secondary_predicates={
                "valid_sequence": valid,
                "covered_by_thm31": covered is not None,
            },
            poly=None,
            score=float(-violations),
            margin=margin,
            features=features,
            raw_vector=raw_vector,
            descriptor=descriptor,
            covered_by_known=covered,
            metadata={"validation": details, "sequence": list(seq) if seq is not None else None},
        )
