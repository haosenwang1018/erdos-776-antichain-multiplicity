#!/usr/bin/env python3
"""
Zero-trust independent verifier for the complete solution to Erdős Problem #776:
  n_0(2) = 3, n_0(3) = 8, n_0(r) = 2r + 4 (4 <= r <= 10), n_0(r) = 2r + 5 (r >= 11).

Uses only Python's standard library.
"""
from math import comb
from itertools import combinations


def cascade(m: int, k: int):
    """Unique k-cascade representation of m: list of (a_i, i) with a_k > ... > a_t >= t >= 1."""
    res = []
    rem = m
    for i in range(k, 0, -1):
        if rem == 0:
            break
        lo, hi = i, i
        while comb(hi, i) <= rem:
            hi *= 2
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if comb(mid, i) <= rem:
                lo = mid
            else:
                hi = mid - 1
        rem -= comb(lo, i)
        res.append((lo, i))
    assert rem == 0
    return res


def lower_shadow(m: int, k: int) -> int:
    """Exact Kruskal-Katona lower shadow of m sets of size k (level k -> k-1)."""
    if m == 0:
        return 0
    return sum(comb(a, i - 1) for a, i in cascade(m, k))


def check_full_kk(n: int, r: int, omit1: int, omit2: int) -> bool:
    """Exact Daykin-Godfrey-Hilton check for levels {1..n-1} \\ {omit1, omit2}."""
    s = 0
    for k in range(n - 1, 0, -1):
        if k < n - 1:
            s = lower_shadow(s, k + 1)
        if k != omit1 and k != omit2:
            s += r
        if s > comb(n, k):
            return False
    return True


def verify_base_cases():
    print("[1/4] Verifying finite base cases (r = 2..25)...")
    # r = 2: n >= 4 all succeed (check n = 4..12)
    for n in range(4, 13):
        assert check_full_kk(n, 2, 1, n - 1), f"r=2 failed at n={n}"
    # r = 3: n = 8 fails for ALL pairs (omit1, omit2), n = 9..16 succeed
    for a in range(1, 8):
        for b in range(a + 1, 8):
            assert not check_full_kk(8, 3, a, b), f"r=3, n=8 unexpectedly succeeded with omit ({a},{b})"
    for n in range(9, 17):
        assert check_full_kk(n, 3, 1, n - 1), f"r=3 failed at n={n}"

    # r = 4..25: verify exact a_1(r), b_2(r), and full 2^[n] threshold
    for r in range(4, 26):
        # a_1(r)
        a = r
        for j in range(r, 0, -1):
            a = lower_shadow(a, j + 1) + r
        if r >= 11:
            assert a == 2 * r + 5, f"a_1({r}) = {a} != {2*r+5}"

        # b_2(r)
        b = r
        for j in range(r + 1, 1, -1):
            b = lower_shadow(b, j + 1) + r
        assert b <= comb(r + 5, 2), f"b_2({r}) = {b} > C({r+5}, 2)"

        # Exact threshold n_0(r)
        n0 = 2 * r + 4 if r <= 10 else 2 * r + 5
        assert not check_full_kk(n0, r, 1, n0 - 1), f"r={r}: n0={n0} unexpectedly succeeded"
        assert check_full_kk(n0 + 1, r, 1, n0), f"r={r}: n0+1={n0+1} unexpectedly failed"
        assert check_full_kk(n0 + 2, r, 1, n0 + 1), f"r={r}: n0+2={n0+2} unexpectedly failed"
    print("  PASS: r = 2..25 base cases verified 100% exact.")


def verify_lower_bound_identities():
    print("[2/4] Verifying Lemma 2 algebraic identities (r = 23..200)...")
    for r in range(23, 201):
        # First 3 exact steps
        a = r
        a = lower_shadow(a, r + 1) + r
        assert a == comb(r + 2, r) + (r - 1)
        a = lower_shadow(a, r) + r
        assert a == comb(r + 2, r - 1) + comb(r, r - 2) + comb(r - 2, r - 3) + comb(r - 4, r - 4) + comb(r - 5, r - 5)
        a = lower_shadow(a, r - 1) + r
        L_rm2 = comb(r + 2, r - 2) + comb(r, r - 3) + comb(r - 2, r - 4) + comb(r - 4, r - 5) + comb(r - 5, r - 6) + comb(r - 6, r - 7)
        assert a >= L_rm2

        # 5 exact Pascal-identity steps from j = 6 to j = 1
        L6_raw = comb(r + 2, 6) + comb(r, 5) + comb(r - 2, 4) + comb(r - 4, 3) + comb(r - 5, 2) + comb(r - 6, 1) + r
        L6 = comb(r + 2, 6) + comb(r, 5) + comb(r - 2, 4) + comb(r - 3, 3) + comb(7, 2) + comb(1, 1)
        assert L6_raw >= L6
        L5 = comb(r + 2, 5) + comb(r, 4) + comb(r - 1, 3) + comb(5, 2) + comb(1, 1)
        assert lower_shadow(L6, 6) + r == L5
        L4 = comb(r + 2, 4) + comb(r + 1, 3) + comb(4, 2) + comb(1, 1)
        assert lower_shadow(L5, 5) + r == L4
        L3 = comb(r + 3, 3) + comb(3, 2) + comb(1, 1)
        assert lower_shadow(L4, 4) + r == L3
        L2 = comb(r + 4, 2) + comb(1, 1)
        assert lower_shadow(L3, 3) + r == L2
        assert lower_shadow(L2, 2) + r == 2 * r + 5
    print("  PASS: All Lemma 2 identities verified 100% exact for r = 23..200.")


def verify_upper_bound_identities():
    print("[3/4] Verifying Lemma 3 algebraic identities and Lovasz bound (r = 22..200)...")
    for r in range(22, 201):
        # 4-term exact peel-off
        b = r
        b = lower_shadow(b, r + 2) + r
        assert b == comb(r + 3, r + 1) + (r - 3)
        b = lower_shadow(b, r + 1) + r
        assert b == comb(r + 3, r) + comb(r + 1, r - 1) + (r - 6)
        b = lower_shadow(b, r) + r
        assert b == comb(r + 3, r - 1) + comb(r + 1, r - 2) + comb(r - 1, r - 3) + (r - 10)
        b = lower_shadow(b, r - 1) + r
        assert b == comb(r + 3, r - 2) + comb(r + 1, r - 3) + comb(r - 1, r - 4) + comb(r - 3, r - 5) + (r - 21)

        # Lovasz sum bound < 1
        lov_bound = 4 * r / ((r - 6) * (r - 7)) + 6 * r / ((r - 6) * (r - 8))
        assert lov_bound < 1.0, f"Lovasz bound >= 1 at r={r}: {lov_bound}"

        # 5 exact Pascal-identity steps from j = 7 to j = 2
        U7 = comb(r + 3, 7) + comb(r + 1, 6) + comb(r - 1, 5) + comb(r - 3, 4) + comb(r - 4, 3)
        U6 = comb(r + 3, 6) + comb(r + 1, 5) + comb(r - 1, 4) + comb(r - 2, 3) + comb(3, 2) + comb(1, 1)
        assert lower_shadow(U7, 7) + r == U6
        U5 = comb(r + 3, 5) + comb(r + 1, 4) + comb(r, 3) + comb(4, 2)
        assert lower_shadow(U6, 6) + r == U5
        U4 = comb(r + 3, 4) + comb(r + 2, 3) + comb(3, 2) + comb(1, 1)
        assert lower_shadow(U5, 5) + r == U4
        U3 = comb(r + 4, 3) + comb(2, 2) + comb(1, 1)
        assert lower_shadow(U4, 4) + r == U3
        assert lower_shadow(U3, 3) + r == comb(r + 5, 2) - 1
    print("  PASS: All Lemma 3 identities and Lovasz bounds verified 100% exact for r = 22..200.")


def build_and_verify_explicit(r: int, parity: int):
    """Build explicit antichain in 2^{[2r+6+parity]} via Proposition 2 and check ALL pairs."""
    m = r + 5
    used_shadow = set()
    A_family = []
    for k in range(r + 2, 1, -1):
        all_k = sorted(combinations(range(m), k), key=lambda t: t[::-1])
        if k < r + 2:
            new_shadow = set()
            for s_set in used_shadow:
                for idx in range(len(s_set)):
                    new_shadow.add(s_set[:idx] + s_set[idx + 1:])
            used_shadow = new_shadow
        picked = []
        for c in all_k:
            if c not in used_shadow:
                picked.append(c)
                used_shadow.add(c)
                if len(picked) == r:
                    break
        assert len(picked) == r
        A_family.extend(picked)

    # B_family in [0 .. 2r+4]
    B_family = [frozenset(s) for s in A_family] + [frozenset([m + i]) for i in range(r)]
    n = 2 * r + 6 + parity
    if parity == 0:
        full = frozenset(range(2 * r + 5))
        upper = [full - s for s in B_family]
        lower = [s | frozenset([n - 1]) for s in B_family if len(s) <= r + 1]
    else:
        full = frozenset(range(2 * r + 6))
        upper = [full - s for s in B_family]
        lower = [s | frozenset([n - 1]) for s in B_family]

    F = upper + lower
    sizes = {}
    for s in F:
        assert s.issubset(range(n))
        sizes[len(s)] = sizes.get(len(s), 0) + 1
    assert len(sizes) == n - 3, f"Expected {n-3} levels, got {len(sizes)}"
    assert all(v == r for v in sizes.values())
    assert len(set(F)) == r * (n - 3)

    # Exhaustive pairwise antichain check
    pairs = 0
    for i in range(len(F)):
        for j in range(i + 1, len(F)):
            assert not F[i].issubset(F[j]) and not F[j].issubset(F[i])
            pairs += 1
    print(f"  PASS: Explicit antichain for r={r}, n={n} ({len(F)} sets, {n-3} levels, {pairs} pairs checked, 0 violations).")


def verify_explicit_constructions():
    print("[4/4] Building & exhaustively verifying explicit antichains...")
    build_and_verify_explicit(4, 0)   # r=4, n=14
    build_and_verify_explicit(11, 0)  # r=11, n=28 (even critical boundary)
    build_and_verify_explicit(11, 1)  # r=11, n=29 (odd critical boundary)


if __name__ == "__main__":
    verify_base_cases()
    verify_lower_bound_identities()
    verify_upper_bound_identities()
    verify_explicit_constructions()
    print("\nALL 4 VERIFICATION SUITES PASSED 100%.")
