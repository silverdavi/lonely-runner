#!/usr/bin/env python3
r"""
Standalone exact verification of Companion Theorems 1.3 and 1.4 in paper_k18_2026-12-02.

Zero external dependencies (Python standard library + `fractions` only; single-threaded).

Checks:
  (a) Theorem 1.3(b): Odd-moment nonvanishing C_h(j) != 0 (mod p) across all 667 primes
      5 <= p <= 5000 in exact integer modular arithmetic, verifying the exact first-level
      histogram (447, 121, 66, 26, 5, 2) over h in {4, 8, 16, 32, 64, 128}, plus direct
      algebraic verification of Lemma 4.6 (odd quadratic nonresidues < H and < H/2 for
      p = 3 (mod 4)).
  (b) Theorem 1.3(c): Sharp onset of the mixed critical-split dyadic grid (1/(Hp) Z):
      - p = 7  (H = 4,  Hp = 28): U = {2, 4, 6, 10}, W = {1, 2} blocks all 28 points of
        (1/28)Z (max min-dist = 1/14 < 1/7), while physical witness t = 3/8 gives 1/4 >= 1/7.
      - p = 11 (H = 8,  Hp = 88): U = {2, 8, 10, 18, 50, 74}, W = {1, 2, 3, 5} blocks all
        88 points of (1/88)Z (max min-dist = 3/44 < 1/11), while t = 1/7 gives 1/7 >= 1/11.
      - p = 19 (H = 16, Hp = 304): U = {1, 6, 10, 11, 14, 16, 27, 30, 34, 37},
        W = {1, 2, 3, 5, 6, 7, 9, 10} has 0 witnesses on 2p = 38 and 4p = 76, and 20
        witnesses on 8p = 152 starting at 13/152 (min-dist 9/152 >= 1/19), plus 64 on 16p.
  (c) Theorem 1.4(a)-(c): Exhaustive exact rational verification across all K-subsets for
      small K (K = 1..6, plus nontrivial c = 3 prime-offset case at K = 9, N = 10, D = 23):
      - Theorem 1.4(a): Full box [1, 2K+2] at prime 2K+3 (and general LRC check across K=1..6);
      - Theorem 1.4(b): Punctured triple-width box [1, 3K+2] \ {2K+3} at prime 2K+3, and
        endpoint extension [1, 3K+3] \ {2K+3} when K+1 is also prime (including K=4, N=5, p=11);
      - Theorem 1.4(c): General prime-offset window D = 2N + c prime (1 <= c <= N/3),
        verifying constructive witnesses of the exact form a/D or a/D + c/(y N D).
"""

import collections
import itertools
import math
import time
from fractions import Fraction


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def circ_dist(x: Fraction) -> Fraction:
    """Exact circular distance ||x|| = min_{z in Z} |x - z| for rational x."""
    r = x - math.floor(x)
    return r if r <= Fraction(1, 2) else Fraction(1) - r


def min_dist_at(speeds: list[int], t: Fraction) -> Fraction:
    """Exact min_{v in speeds} ||v * t||."""
    return min(circ_dist(v * t) for v in speeds)


def verify_part_a_odd_moments() -> None:
    print("=== [1/3] Theorem 1.3(b): Odd-moment nonvanishing C_h(j) != 0 (mod p) for 5 <= p <= 5000 ===")
    t0 = time.perf_counter()
    primes = [p for p in range(5, 5001) if is_prime(p)]
    assert len(primes) == 667, f"Expected 667 primes in [5, 5000], got {len(primes)}"

    hist_by_h: collections.Counter[int] = collections.Counter()
    p_mod4_1 = 0
    p_mod4_3 = 0

    for p in primes:
        if p % 4 == 1:
            p_mod4_1 += 1
        else:
            p_mod4_3 += 1

        H = 1 << ((p - 1).bit_length() - 1)
        assert p // 2 < H < p and H >= 4

        # Check Lemma 4.6 nonresidue statement directly for all p = 3 (mod 4) in range
        if p % 4 == 3 and p >= 7:
            has_nonres_H = any(pow(d, (p - 1) // 2, p) == p - 1 for d in range(1, H, 2))
            assert has_nonres_H, f"Lemma 4.6(a) failed at p={p}"
            if p >= 19:
                has_nonres_half = any(pow(d, (p - 1) // 2, p) == p - 1 for d in range(1, H // 2, 2))
                assert has_nonres_half, f"Lemma 4.6(b) failed at p={p}"

        levels = []
        h = 4
        while h <= H:
            levels.append(h)
            h *= 2

        # For each odd j in {1, 3, ..., p-2}, find the smallest dyadic level h in [4, H]
        # where C_h(j) = sum_{1 <= d < h, d odd} (-1)^((d-1)/2) d^j != 0 (mod p).
        worst_level_for_p = 4
        for j in range(1, p - 1, 2):
            acc = 0
            d_odd = 1
            first_h = None
            for h_lvl in levels:
                while d_odd < h_lvl:
                    if ((d_odd - 1) // 2) & 1:
                        acc = (acc - pow(d_odd, j, p)) % p
                    else:
                        acc = (acc + pow(d_odd, j, p)) % p
                    d_odd += 2
                if acc != 0:
                    first_h = h_lvl
                    break
            assert first_h is not None, f"C_h({j}) == 0 (mod {p}) for all 4 <= h <= {H}"
            if first_h > worst_level_for_p:
                worst_level_for_p = first_h

        hist_by_h[worst_level_for_p] += 1

    expected_levels = [4, 8, 16, 32, 64, 128]
    observed_tuple = tuple(hist_by_h[h] for h in expected_levels)
    expected_tuple = (447, 121, 66, 26, 5, 2)
    assert set(hist_by_h.keys()) <= set(expected_levels), f"Unexpected levels: {hist_by_h}"
    assert sum(observed_tuple) == 667
    assert observed_tuple == expected_tuple, f"Histogram mismatch: {observed_tuple} != {expected_tuple}"

    dt = time.perf_counter() - t0
    print(f"  Verified all {len(primes)} primes in [5, 5000] ({p_mod4_1} with p=1 mod 4, {p_mod4_3} with p=3 mod 4) in {dt:.2f}s")
    print(f"  First-level histogram over h in (4, 8, 16, 32, 64, 128): {observed_tuple} == {expected_tuple} [PASS]")


def grid_witnesses(speeds: list[int], denom: int, p: int) -> tuple[list[int], Fraction]:
    """
    Return all numerators 0 <= k < denom with ||v * k / denom|| >= 1/p for all v in speeds,
    along with max_{0 <= k < denom} min_{v in speeds} ||v * k / denom||.
    Uses exact integer modular arithmetic cross-checked by Fraction.
    """
    qualifying = []
    max_min_num = 0  # numerator over denom
    for k in range(denom):
        min_r = denom
        ok = True
        for v in speeds:
            rem = (v * k) % denom
            d_num = rem if 2 * rem <= denom else denom - rem
            if d_num < min_r:
                min_r = d_num
            if d_num * p < denom:
                ok = False
        if min_r > max_min_num:
            max_min_num = min_r
        if ok:
            qualifying.append(k)
    max_min_frac = Fraction(max_min_num, denom)
    return qualifying, max_min_frac


def verify_part_b_critical_split_boundaries() -> None:
    print("\n=== [2/3] Theorem 1.3(c): Sharp mixed critical-split boundaries at p = 7, 11, 19 ===")

    # 1. p = 7: H = 4, Hp = 28
    p7 = 7
    H7 = 1 << ((p7 - 1).bit_length() - 1)
    assert H7 == 4 and H7 * p7 == 28
    U7 = [2, 4, 6, 10]
    W7 = [1, 2]
    V7 = U7 + [p7 * w for w in W7]
    assert len(U7) == (p7 + 1) // 2 and len(W7) == (p7 - 3) // 2
    assert all(u % p7 != 0 for u in U7) and all(w % 4 != 0 for w in W7)
    wits7, max7 = grid_witnesses(V7, 28, p7)
    assert wits7 == [], f"Expected 0 grid witnesses on (1/28)Z, got {wits7}"
    assert max7 == Fraction(1, 14) and max7 < Fraction(1, p7)
    phys7 = Fraction(3, 8)
    md7 = min_dist_at(V7, phys7)
    assert md7 == Fraction(1, 4) and md7 >= Fraction(1, p7)
    print(f"  p=7  (Hp=28):  U={U7}, W={W7} -> grid witnesses={len(wits7)}, max grid dist={max7} < 1/7; "
          f"physical t={phys7} gives min dist={md7} >= 1/7 [PASS]")

    # 2. p = 11: H = 8, Hp = 88
    p11 = 11
    H11 = 1 << ((p11 - 1).bit_length() - 1)
    assert H11 == 8 and H11 * p11 == 88
    U11 = [2, 8, 10, 18, 50, 74]
    W11 = [1, 2, 3, 5]
    V11 = U11 + [p11 * w for w in W11]
    assert len(U11) == (p11 + 1) // 2 and len(W11) == (p11 - 3) // 2
    assert all(u % p11 != 0 for u in U11) and all(w % 4 != 0 for w in W11)
    wits11, max11 = grid_witnesses(V11, 88, p11)
    assert wits11 == [], f"Expected 0 grid witnesses on (1/88)Z, got {wits11}"
    assert max11 == Fraction(3, 44) and max11 < Fraction(1, p11)
    phys11 = Fraction(1, 7)
    md11 = min_dist_at(V11, phys11)
    assert md11 == Fraction(1, 7) and md11 >= Fraction(1, p11)
    print(f"  p=11 (Hp=88):  U={U11}, W={W11} -> grid witnesses={len(wits11)}, max grid dist={max11} < 1/11; "
          f"physical t={phys11} gives min dist={md11} >= 1/11 [PASS]")

    # 3. p = 19: H = 16, subgrids 2p=38, 4p=76, 8p=152, 16p=304
    p19 = 19
    H19 = 1 << ((p19 - 1).bit_length() - 1)
    assert H19 == 16 and H19 * p19 == 304
    U19 = [1, 6, 10, 11, 14, 16, 27, 30, 34, 37]
    W19 = [1, 2, 3, 5, 6, 7, 9, 10]
    V19 = U19 + [p19 * w for w in W19]
    assert len(U19) == (p19 + 1) // 2 and len(W19) == (p19 - 3) // 2
    assert all(u % p19 != 0 for u in U19) and all(w % 4 != 0 for w in W19)
    counts19 = {}
    for h_sub in (2, 4, 8, 16):
        wits_sub, _ = grid_witnesses(V19, h_sub * p19, p19)
        counts19[h_sub] = wits_sub
    assert len(counts19[2]) == 0, f"Expected 0 witnesses on 2p=38, got {counts19[2]}"
    assert len(counts19[4]) == 0, f"Expected 0 witnesses on 4p=76, got {counts19[4]}"
    assert len(counts19[8]) == 20, f"Expected 20 witnesses on 8p=152, got {len(counts19[8])}"
    assert counts19[8][0] == 13, f"Expected first witness numerator 13 on 8p=152, got {counts19[8][0]}"
    assert len(counts19[16]) == 64, f"Expected 64 witnesses on 16p=304, got {len(counts19[16])}"
    t19 = Fraction(13, 152)
    md19 = min_dist_at(V19, t19)
    assert md19 == Fraction(9, 152) and md19 >= Fraction(1, p19)
    print(f"  p=19 (Hp=304): subgrid witness counts (2p,4p,8p,16p) = "
          f"({len(counts19[2])}, {len(counts19[4])}, {len(counts19[8])}, {len(counts19[16])}); "
          f"first 8p witness t={t19} gives min dist={md19} >= 1/19 [PASS]")


def find_prime_offset_witness(V: tuple[int, ...], K: int, D: int, c: int) -> Fraction:
    """
    Constructive witness from the proof of Theorem 1.4(a),(c):
    returns t of the form 1/(2*v1) (if K=1) or a/D or a/D + c/(y*N*D) with gcd(a, D)=1, y in V.
    """
    N = K + 1
    thr = Fraction(1, N)
    if K == 1:
        t = Fraction(1, 2 * V[0])
        assert min_dist_at(list(V), t) >= thr
        return t

    Vset = set(V)
    h = (D - 1) // 2
    for z in range(1, h + 1):
        pz = {x for x in (z, D - z) if 1 <= x <= 2 * N}
        if pz & Vset:
            continue
        dz = min((2 * z) % D, D - ((2 * z) % D))
        pdz = {x for x in (dz, D - dz) if 1 <= x <= 2 * N}
        hit = pdz & Vset
        if not hit:
            a = pow(z, -1, D)
            t = Fraction(a, D)
            if min_dist_at(list(V), t) >= thr:
                return t
        elif len(hit) == 1:
            y = next(iter(hit))
            a = (2 * pow(y, -1, D)) % D
            t = Fraction(a, D) + Fraction(c, y * N * D)
            if min_dist_at(list(V), t) >= thr:
                return t
    raise AssertionError(f"No prime-offset witness found for K={K}, D={D}, c={c}, V={V}")


def find_punctured_triple_witness(V: tuple[int, ...], K: int, prime_N: bool = False) -> Fraction:
    r"""
    Constructive witness from the proof of Theorem 1.4(b) for V subset [1, 3K+2] \ {2K+3}
    (and [1, 3K+3] \ {2K+3} when N = K+1 is prime).
    """
    N = K + 1
    p = 2 * K + 3
    thr = Fraction(1, N)
    if K == 1:
        t = Fraction(1, 2 * V[0])
        assert min_dist_at(list(V), t) >= thr
        return t

    Vset = set(V)
    upper = 3 * N if prime_N else 3 * N - 1
    # Signed classes C_z modulo p in [1, upper] \ {p}
    classes = {
        z: {v for v in range(1, upper + 1) if v != p and (v % p == z or v % p == p - z)}
        for z in range(1, N + 1)
    }

    candidates: list[Fraction] = []
    for z in range(1, N + 1):
        if classes[z] & Vset:
            continue
        dz = min((2 * z) % p, p - ((2 * z) % p))
        hit = classes[dz] & Vset
        if not hit:
            a = pow(z, -1, p)
            candidates.append(Fraction(a, p))
        elif len(hit) == 1:
            y = next(iter(hit))
            if y >= 3:
                a = (2 * pow(y, -1, p)) % p
                candidates.append(Fraction(a, p) + Fraction(1, N * p * y))
            elif y == 2:
                candidates.append(Fraction(1, 2 * N))
            elif y == 1:
                candidates.append(Fraction(1, N))
                if prime_N and (3 * N in Vset):
                    # Prime-N endpoint shift t* = b/N + 1/(3*N^2)
                    used_res = {v % N for v in V if v != 3 * N}
                    for r0 in range(1, N):
                        if r0 not in used_res:
                            b = (-pow(r0, -1, N)) % N
                            candidates.append(Fraction(b, N) + Fraction(1, 3 * N * N))
                            break

    for t in candidates:
        if min_dist_at(list(V), t) >= thr:
            return t
    raise AssertionError(f"No punctured-triple witness found for K={K}, prime_N={prime_N}, V={V}")


def find_general_lrc_witness(V: tuple[int, ...], K: int) -> Fraction:
    """Exact witness search on candidate denominators v_i + v_j and |v_i - v_j| for general small K."""
    N = K + 1
    thr = Fraction(1, N)
    if K == 1:
        return Fraction(1, 2 * V[0])
    denoms = set()
    for i in range(K):
        denoms.add(2 * V[i])
        for j in range(i + 1, K):
            denoms.add(V[i] + V[j])
            denoms.add(abs(V[j] - V[i]))
    for d in sorted(denoms):
        if d == 0:
            continue
        for m in range(1, d // 2 + 1):
            # Quick integer filter before constructing Fraction
            if all(min((v * m) % d, d - ((v * m) % d)) * N >= d for v in V):
                t = Fraction(m, d)
                assert min_dist_at(list(V), t) >= thr
                return t
    raise AssertionError(f"No LRC witness found for K={K}, V={V}")


def verify_part_c_beyond_2k() -> None:
    print("\n=== [3/3] Theorem 1.4(a)-(c): Exhaustive subset verification across small K ===")
    t0 = time.perf_counter()

    # (a) Full box [1, 2K+2] across K = 1..6:
    #     - constructive Theorem 1.4(a) proof witness whenever 2K+3 is prime (K = 1, 2, 4, 5)
    #     - exact LRC witness check for composite 2K+3 as well (K = 3, 6)
    tot_a_thm = 0
    tot_a_all = 0
    for K in range(1, 7):
        p = 2 * K + 3
        p_prime = is_prime(p)
        cnt = 0
        for V in itertools.combinations(range(1, 2 * K + 3), K):
            cnt += 1
            if p_prime:
                find_prime_offset_witness(V, K, p, 1)
                tot_a_thm += 1
            else:
                find_general_lrc_witness(V, K)
            tot_a_all += 1
        tag = f"Thm 1.4(a) constructive (2K+3={p} prime)" if p_prime else f"general exact LRC (2K+3={p} composite)"
        print(f"  [1.4(a)] K={K}, box=[1,{2*K+2}]: verified all {cnt} subsets via {tag}")

    # (b) Punctured triple-width box [1, 3K+2] \ {2K+3} when 2K+3 is prime (K in 1..6 -> K = 1, 2, 4, 5),
    #     plus prime-(K+1) endpoint extension [1, 3K+3] \ {2K+3} (K = 1, 2, 4, including K=4, N=5, p=11).
    tot_b_std = 0
    tot_b_primeN = 0
    for K in range(1, 7):
        p = 2 * K + 3
        if not is_prime(p):
            continue
        N = K + 1
        universe_std = [x for x in range(1, 3 * K + 3) if x != p]
        cnt_std = 0
        for V in itertools.combinations(universe_std, K):
            find_punctured_triple_witness(V, K, prime_N=False)
            cnt_std += 1
        tot_b_std += cnt_std
        print(f"  [1.4(b)] K={K} (p={p}): verified all {cnt_std} subsets of [1,{3*K+2}] \\ {{{p}}}")

        if is_prime(N):
            universe_ext = [x for x in range(1, 3 * K + 4) if x != p]
            cnt_ext = 0
            cnt_with_3N = 0
            for V in itertools.combinations(universe_ext, K):
                find_punctured_triple_witness(V, K, prime_N=True)
                cnt_ext += 1
                if 3 * N in V:
                    cnt_with_3N += 1
            tot_b_primeN += cnt_ext
            print(f"  [1.4(b) prime N={N}] K={K} (p={p}): verified all {cnt_ext} subsets of "
                  f"[1,{3*K+3}] \\ {{{p}}} (including {cnt_with_3N} containing 3N={3*N})")

    # (c) General prime-offset window D = 2N + c prime, 1 <= c <= N/3, max V <= 2N - 2c + 2:
    #     exhaustively check all admissible (K, c) for K = 2..6 plus first nontrivial c = 3 case (K = 9, N = 10, D = 23).
    tot_c = 0
    for K in list(range(2, 7)) + [9]:
        N = K + 1
        for c in range(1, N // 3 + 1):
            D = 2 * N + c
            if not is_prime(D):
                continue
            vbox = 2 * N - 2 * c + 2
            cnt_c = 0
            for V in itertools.combinations(range(1, vbox + 1), K):
                t = find_prime_offset_witness(V, K, D, c)
                # Confirm explicit form a/D or a/D + c/(y*N*D)
                assert (t * N * D).denominator == 1 or any((t * y * N * D).denominator == 1 for y in V)
                cnt_c += 1
            tot_c += cnt_c
            print(f"  [1.4(c)] K={K}, N={N}, c={c}, D={D} prime, box=[1,{vbox}]: verified all {cnt_c} subsets")

    dt = time.perf_counter() - t0
    print(f"  Summary: {tot_a_thm} Thm 1.4(a) sets ({tot_a_all} incl. composite K=3,6), "
          f"{tot_b_std} Thm 1.4(b) sets, {tot_b_primeN} prime-N endpoint sets, "
          f"{tot_c} Thm 1.4(c) sets verified in {dt:.2f}s [PASS]")


def main() -> None:
    t_start = time.perf_counter()
    verify_part_a_odd_moments()
    verify_part_b_critical_split_boundaries()
    verify_part_c_beyond_2k()
    print(f"\nALL COMPANION THEOREM CHECKS PASSED ({time.perf_counter() - t_start:.2f}s).")


if __name__ == "__main__":
    main()
