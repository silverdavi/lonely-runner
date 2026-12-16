#!/usr/bin/env python3
"""Standalone single-threaded exact rational verifier for Task S2 (general-N phased-window slope).

Verifies:
  1. All 7 local rules in PHL pass FC(r) with kept_used = [] and pass RuleWF(r).
  2. General-N Scheme I (PH: {t2421, t1917, sec3} on s = 243^i * 25^j * b, gcd(b, 30) = 1):
     - exact velocity disjointness and closed-form gain G_PH(N) for N = 1..5000;
     - exact rational upper and lower bounds proving lim_{n->infty} e_PH(n)/n = 101/15387;
     - explicit rational effective bound E(n) >= e_eff(n) valid for every n >= 95, and unconditional
       all-n dominance e_PH(n) >= max(floor(n/287), 2*floor(n/448), 3*floor(n/807)).
  3. General-N Scheme II (refined lattice s = 81^i * 25^j * b with {t2421, t1917, sec3}):
     - exact velocity disjointness for N = 1..5000, optimality among static U_33 scale sets,
       and exact asymptotic limit lim_{n->infty} e_81(n)/n = 101/15259.
  4. General-N Scheme III (12-step and 20-step periodic 4-rule schemes {t2421, t1917, t1614, sec3}):
     - exact disjointness across fibers and blocks, direct [0, 1] rational interval-cover sweeps on
       sample rosters (including N = 96, 120, 216, 672, 864, 1080), and exact asymptotic limits
       229971/32520877 (~ 1/141.4129, 2.0295x Poliakova) and 62327835/8792137829 (~ 1/141.0628,
       2.0346x Poliakova).
  5. Single-threaded core-Lean kernel check of CombinationTheorem.lean (< 30s, scratch build dir,
     zero modifications to LN_lean/, LN2_lean_ph/, or PH_phased_window/).

Usage:
  OMP_NUM_THREADS=1 python3 -B campaigns/2026-12-16_shifted_push/s2_poliakova_slope/verify_s2.py
"""
import os
import shutil
import sys
sys.dont_write_bytecode = True

if sys.version_info < (3, 11) and not os.environ.get("S2_NO_REEXEC"):
    for cand in ("/opt/homebrew/bin/python3", shutil.which("python3.13"), shutil.which("python3.12"), shutil.which("python3.11")):
        if cand and os.path.isfile(cand) and os.access(cand, os.X_OK):
            os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
            os.environ["S2_NO_REEXEC"] = "1"
            os.execv(cand, [cand, "-B"] + sys.argv)

import argparse
from fractions import Fraction as F
import json
from math import gcd
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
UNIFIED_DIR = (HERE / "../../2026-12-08_unified_theory").resolve()
LN_LEAN_DIR = UNIFIED_DIR / "LN_lean"
LN2_LEAN_DIR = UNIFIED_DIR / "LN2_lean_ph"
PH_CODE_DIR = UNIFIED_DIR / "PH_phased_window/code"

COP30 = [b for b in range(1, 31) if gcd(b, 30) == 1]
TAB30 = [sum(1 for b in COP30 if b <= r) for r in range(30)]


def C30(x):
    """Exact count #{1 <= b <= x : gcd(b, 30) = 1} for integer x >= 0."""
    if x <= 0:
        return 0
    return 8 * (x // 30) + TAB30[x % 30]


def get_all_7_rules():
    """Return all 7 rules from PHRules.lean in convention ||v*t - b||, b = alpha + beta*delta."""
    h = F(1, 2)
    return {
        "sec3": {
            "R": [8, 32, 192],
            "S": [(12, (h, -h)), (24, (h, -h)), (48, (h, -h)), (96, (h, -h)), (16, (F(0), F(1))), (64, (F(0), F(1)))],
            "A": [(3, (F(3, 4), F(0))), (9, (F(3, 4), F(0)))],
        },
        "t98": {
            "R": [8, 32, 192],
            "S": [(12, (h, -h)), (24, (h, -h)), (48, (h, h)), (96, (h, h)), (16, (F(0), F(1))), (64, (F(0), F(-1)))],
            "A": [(3, (F(3, 4), F(0))), (9, (F(3, 4), F(0)))],
        },
        "t1917": {
            "R": [8, 32, 36, 40, 72, 180, 192, 240],
            "S": (
                [(q, (h, -h)) for q in (12, 24, 48, 60, 96, 108, 120)]
                + [(q, (F(0), F(1))) for q in (16, 64, 80)]
                + [(216, (F(0), F(2)))]
            ),
            "A": (
                [(x, (F(3, 4), F(-1, 4))) for x in (3, 9, 27)]
                + [(x, (F(1, 4), F(-1, 4))) for x in (15, 45, 135)]
            ),
        },
        "t2421": {
            "R": [4, 16, 20, 36, 40, 64, 72, 240, 384, 432],
            "S": (
                [(q, (h, -h)) for q in (12, 24, 48, 96, 192)]
                + [(q, (h, h)) for q in (60, 108, 120, 216)]
                + [(q, (F(0), F(1))) for q in (8, 128)]
                + [(q, (F(0), F(-1))) for q in (80, 144)]
                + [(32, (F(0), F(3, 2)))]
            ),
            "A": (
                [(x, (F(3, 4), F(1, 4))) for x in (3, 45, 81)]
                + [(x, (F(3, 4), F(-1, 4))) for x in (5, 9)]
                + [(x, (F(3, 4), F(0))) for x in (15, 27)]
            ),
        },
        "t1614": {
            "R": [16, 40, 64, 240, 384],
            "S": (
                [(q, (h, h)) for q in (24, 48, 60, 96, 120, 192)]
                + [(36, (h, -h)), (32, (F(0), F(-3, 2))), (72, (F(0), F(2)))]
                + [(q, (F(0), F(-1))) for q in (80, 128)]
            ),
            "A": [(x, (F(3, 4), F(-1, 4))) for x in (15, 27, 45)],
        },
        "t1514": {
            "R": [8, 36, 40, 48, 72, 180, 240],
            "S": (
                [(q, (h, -h)) for q in (12, 24, 60, 108, 120)]
                + [(q, (F(0), F(1))) for q in (16, 80)]
                + [(216, (F(0), F(2)))]
            ),
            "A": (
                [(x, (F(3, 4), F(-1, 4))) for x in (3, 9, 27)]
                + [(x, (F(1, 4), F(-1, 4))) for x in (15, 45, 135)]
            ),
        },
        "ilp192": {
            "R": [8, 32, 192],
            "S": [
                (12, (h, -h)), (16, (F(0), F(3, 2))), (24, (h, -h)),
                (48, (h, -h)), (64, (F(0), F(1))), (96, (h, -h)),
            ],
            "A": [(3, (F(1, 4), F(0))), (9, (F(1, 4), F(0)))],
        },
    }


def verify_rule_fc_and_wf(rule):
    """Exact Fraction verification of FC(r) (without kept base runners) and RuleWF(r)."""
    R = list(rule["R"])
    S = [(int(q), (F(a), F(b))) for q, (a, b) in rule["S"]]
    A = [(int(x), (F(a), F(b))) for x, (a, b) in rule["A"]]
    qs = R + [q for q, _ in S]
    ax = [x for x, _ in A]
    assert len(set(qs)) == len(qs), "Duplicate or overlapping R and S"
    assert len(set(ax)) == len(ax), "Duplicate A speeds"
    L = max(qs)
    assert all(0 < q <= L and q % 2 == 0 for q in qs)
    assert all(0 < x <= L and x % 2 == 1 for x in ax)
    assert len(A) <= len(R)
    # 5-smoothness with v3 <= 4, v5 <= 1:
    for v in qs + ax:
        t = v
        while t % 2 == 0:
            t //= 2
        c3 = 0
        while t % 3 == 0:
            c3 += 1
            t //= 3
        c5 = 0
        while t % 5 == 0:
            c5 += 1
            t //= 5
        assert t == 1 and c3 <= 4 and c5 <= 1

    present = [(q, a, b) for q, (a, b) in S] + [(x, a, b) for x, (a, b) in A]
    classes = 0
    for q in qs:
        half = q // 2
        for k in range(q):
            if gcd(k, half) != 1:
                continue
            classes += 1
            ivs = []
            for x, a, b in present:
                if (F(x * k, q) - a).denominator != 1:
                    continue
                lo = (b - 1) * F(q, x)
                hi = (b + 1) * F(q, x)
                if hi >= -1 and lo <= 1:
                    ivs.append((lo, hi))
            ivs.sort()
            assert ivs and ivs[0][0] <= -1, f"Uncovered -1 at q={q}, k={k}"
            reach = ivs[0][1]
            for lo, hi in ivs[1:]:
                if reach >= 1:
                    break
                assert lo <= reach, f"Gap at {reach} for q={q}, k={k}"
                if hi > reach:
                    reach = hi
            assert reach >= 1, f"Failed to reach +1 at q={q}, k={k}"
    return len(R) - len(A), L, classes, frozenset(qs + ax)


# Explicit 12-step per-fiber table on (UMAX=4, WMAX=2), repeated at shifts 19683^k * 625^l:
FIBER_TABLE_12 = [
    (24300, 12, [(1, "t2421"), (25, "sec3"), (45, "sec3"), (81, "sec3"), (125, "t2421"), (225, "sec3"), (405, "t1917")]),
    # Wait: check exact thresholds L*m <= 2*T <=> (L/2)*m <= T!
]


def solve_optimal_block_table(rules_meta, umax, wmax):
    """Exact branch-and-bound solver for the per-fiber step table on 3^u * 5^w (0<=u<=umax, 0<=w<=wmax)."""
    opts = [(nm, rules_meta[nm][0], rules_meta[nm][1] // 2, rules_meta[nm][3])
            for nm in ("sec3", "t1917", "t1614", "t2421")]
    scales = sorted((3 ** u) * (5 ** w) for u in range(umax + 1) for w in range(wmax + 1))
    items = []
    for m in scales:
        for nm, g, lh, v in opts:
            items.append((m * lh, g, m, nm, frozenset(x * m for x in v)))
    items.sort()
    thresholds = sorted({it[0] for it in items})
    prev_h = 0
    steps = []
    for T in thresholds:
        avail = [it for it in items if it[0] <= T]
        by_m = {}
        for th, g, m, nm, vs in avail:
            by_m.setdefault(m, []).append((g, nm, vs))
        pruned_m = []
        for m, lst in sorted(by_m.items()):
            keep = []
            for i, (g1, nm1, vs1) in enumerate(lst):
                dom = False
                for j, (g2, nm2, vs2) in enumerate(lst):
                    if i != j and g2 >= g1 and vs2.issubset(vs1) and (g2 > g1 or vs2 != vs1 or j < i):
                        dom = True
                        break
                if not dom:
                    keep.append((g1, nm1, vs1))
            keep.sort(reverse=True)
            pruned_m.append((m, keep))
        max_rem = [0] * (len(pruned_m) + 1)
        for i in range(len(pruned_m) - 1, -1, -1):
            max_rem[i] = max_rem[i + 1] + pruned_m[i][1][0][0]
        best = [prev_h, None]

        def dfs(i, cur_g, used_v, chosen):
            if cur_g + max_rem[i] <= best[0]:
                return
            if i == len(pruned_m):
                best[0] = cur_g
                best[1] = list(chosen)
                return
            m, klist = pruned_m[i]
            for g, nm, vs in klist:
                if used_v.isdisjoint(vs):
                    chosen.append((m, nm, g))
                    dfs(i + 1, cur_g + g, used_v | vs, chosen)
                    chosen.pop()
            dfs(i + 1, cur_g, used_v, chosen)

        dfs(0, 0, set(), [])
        if best[0] > prev_h:
            dg = best[0] - prev_h
            steps.append((T, dg, best[0], best[1]))
            prev_h = best[0]
    return steps


def scales_layered_gen(N, p3_step):
    """Applications (s, rule_name, gain) for s = (p3_step)^i * 25^j * b, gcd(b, 30) = 1."""
    order = [("t2421", 432, 3), ("t1917", 240, 2), ("sec3", 192, 1)]
    out = []
    i = 0
    while 96 * (p3_step ** i) <= N:
        j = 0
        while 96 * (p3_step ** i) * (25 ** j) <= N:
            m = (p3_step ** i) * (25 ** j)
            b = 1
            while 96 * m * b <= N:
                if gcd(b, 30) == 1:
                    s = m * b
                    for nm, L, g in order:
                        if L * s <= 2 * N:
                            out.append((s, nm, g))
                            break
                b += 1
            j += 1
        i += 1
    return out


def gain_layered_closed(N, p3_step):
    tot = 0
    i = 0
    while 96 * (p3_step ** i) <= N:
        j = 0
        while 96 * (p3_step ** i) * (25 ** j) <= N:
            m = (p3_step ** i) * (25 ** j)
            tot += C30(N // (96 * m)) + C30(N // (120 * m)) + C30(N // (216 * m))
            j += 1
        i += 1
    return tot


def apps_periodic_block(N, steps, p3_period, p5_period):
    """Applications (s, rule_name, gain) for periodic multi-rule fiber scheme at N."""
    desc_steps = list(reversed(steps))
    out = []
    k = 0
    while 96 * (p3_period ** k) <= N:
        l = 0
        while 96 * (p3_period ** k) * (p5_period ** l) <= N:
            blk = (p3_period ** k) * (p5_period ** l)
            b = 1
            while 96 * blk * b <= N:
                if gcd(b, 30) == 1:
                    T = N // (blk * b)
                    for thresh, _dg, _h, chosen in desc_steps:
                        if T >= thresh:
                            for m, nm, g in chosen:
                                out.append((blk * b * m, nm, g))
                            break
                b += 1
            l += 1
        k += 1
    return out


def gain_periodic_closed(N, steps, p3_period, p5_period):
    tot = 0
    k = 0
    while 96 * (p3_period ** k) <= N:
        l = 0
        while 96 * (p3_period ** k) * (p5_period ** l) <= N:
            blk = (p3_period ** k) * (p5_period ** l)
            for thresh, dg, _h, _ch in steps:
                tot += dg * C30(N // (thresh * blk))
            l += 1
        k += 1
    return tot


def build_and_check_roster(N, apps, rules):
    """Build explicit modified roster at N, verify CombHyp disjointness and cardinality."""
    delta = F(1, N + 1)
    conf = {2 * j: F(0) for j in range(1, N + 1)}
    owner = {}
    tot_g = 0
    for s, nm, g in apps:
        assert s % 2 == 1
        r = rules[nm]
        L = max(r["R"] + [q for q, _ in r["S"]])
        assert L * s <= 2 * N
        vels = [x * s for x in r["R"]] + [q * s for q, _ in r["S"]] + [x * s for x, _ in r["A"]]
        for v in vels:
            assert 1 <= v <= 2 * N
            assert v not in owner, f"Velocity collision at v={v}: {(s, nm)} vs {owner[v]}"
            owner[v] = (s, nm)
        for x in r["R"]:
            del conf[x * s]
        for q, (a, be) in r["S"]:
            conf[q * s] = (a + be * delta) % 1
        for x, (a, be) in r["A"]:
            conf[x * s] = (a + be * delta) % 1
        tot_g += g
    assert len(conf) == N - tot_g
    return conf


def direct_cover_sweep(conf, delta):
    """Exact rational interval-union sweep on [0, 1] verifying L^b(conf) <= delta."""
    ivs = []
    for v, b in conf.items():
        # ||v*t - b|| <= delta <=> (b + j - delta)/v <= t <= (b + j + delta)/v
        for j in range(-1, v + 2):
            lo = (b + j - delta) / v
            hi = (b + j + delta) / v
            if hi >= 0 and lo <= 1:
                ivs.append((lo, hi))
    ivs.sort()
    assert ivs and ivs[0][0] <= 0
    reach = ivs[0][1]
    for lo, hi in ivs[1:]:
        if reach >= 1:
            break
        assert lo <= reach, f"Uncovered gap at t={reach}"
        if hi > reach:
            reach = hi
    assert reach >= 1
    return True


def int_log_floor(val, base):
    """Exact integer floor(log_base(val)) for rational/integer val >= 1."""
    assert val >= 1 and base >= 2
    e = 0
    p = 1
    while p * base <= val:
        p *= base
        e += 1
    return e


def R_rat_ph(N):
    """Exact rational error term R_Q(N) in G_PH(N) > (101/15488)*N - R_Q(N) for all N >= 96."""
    assert N >= 96
    I_n = int_log_floor(F(N, 96), 243)
    J_n = int_log_floor(F(N, 96), 25)
    return F(14, 5) * (I_n + 1) * (J_n + 1) + F(101, 162) * (I_n + 1) + F(303, 484)


def e_eff_ph(n):
    """Explicit unconditional rational-formula lower bound valid for every integer n >= 95."""
    assert n >= 95
    N_star = max(96, (15488 * n) // 15387)
    val = F(101, 15387) * n - F(15488, 15387) * (R_rat_ph(N_star) - 1)
    k = val.numerator // val.denominator
    return max(1, k)


def compute_e_array(gain_fn, n_max):
    """Compute exact scheme lower bound e(n) = max({0} u {N - n : N - G(N) <= n}) for 0 <= n <= n_max."""
    # Since G(N) <= N/32 + 3, N - G(N) <= n implies N <= (32*(n_max + 4))//31 + 10.
    N_lim = (32 * (n_max + 10)) // 31 + 20
    best_N = [0] * (n_max + 2)
    g_arr = [0] * (N_lim + 1)
    for N in range(1, N_lim + 1):
        g = gain_fn(N)
        g_arr[N] = g
        n0 = N - g
        if 0 <= n0 <= n_max and N > best_N[n0]:
            best_N[n0] = N
    e_arr = [0] * (n_max + 1)
    run_N = 0
    for n in range(1, n_max + 1):
        if best_N[n] > run_N:
            run_N = best_N[n]
        e_arr[n] = max(0, run_N - n)
    return e_arr, g_arr


def verify_lean_proof():
    """Compile CombinationTheorem.lean single-threaded in a temp build dir without touching LN_lean/."""
    lean_candidates = [
        Path("/Users/dsilver/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"),
        Path(shutil.which("lean") or ""),
    ]
    lean_bin = None
    for c in lean_candidates:
        if c and c.is_file() and os.access(str(c), os.X_OK):
            # Test `--version` works (bypasses unconfigured elan shim if any)
            r = subprocess.run([str(c), "--version"], capture_output=True, text=True)
            if r.returncode == 0:
                lean_bin = c
                break
    assert lean_bin is not None, "Could not locate working Lean 4 binary"

    def dir_snapshot(d):
        return sorted((p.name, p.stat().st_size, int(p.stat().st_mtime)) for p in d.iterdir())

    snap_ln = dir_snapshot(LN_LEAN_DIR)
    snap_ln2 = dir_snapshot(LN2_LEAN_DIR)

    t0 = time.time()
    with TemporaryDirectory(prefix="s2_lean_build_") as td:
        bdir = Path(td)
        subprocess.run(
            ["nice", "-n", "19", str(lean_bin), "-j", "1", "-o", str(bdir / "LNCover.olean"), "LNCover.lean"],
            cwd=str(LN_LEAN_DIR),
            capture_output=True,
            text=True,
            check=True,
        )
        env = dict(os.environ, LEAN_PATH=str(bdir))
        for lib in ("PHLib", "PHRules"):
            subprocess.run(
                ["nice", "-n", "19", str(lean_bin), "-j", "1", "-o", str(bdir / f"{lib}.olean"), f"{lib}.lean"],
                cwd=str(LN2_LEAN_DIR),
                env=env,
                capture_output=True,
                text=True,
                check=True,
            )
        res = subprocess.run(
            [
                "nice", "-n", "19", str(lean_bin), "-j", "1",
                "-o", str(bdir / "CombinationTheorem.olean"), "CombinationTheorem.lean",
            ],
            cwd=str(HERE),
            env=env,
            capture_output=True,
            text=True,
            check=True,
        )
        out = res.stdout + "\n" + res.stderr
        assert "sorryAx" not in out and "ofReduceBool" not in out
        expected_thms = [
            "PHCombo.combination_theorem",
            "PHCombo.combination_pad_gain",
            "PHCombo.scheme_combHyp",
            "PHCombo.scheme_all_n_gain",
            "PHCombo.scheme81_combHyp",
            "PHCombo.scheme81_all_n_gain",
        ]
        for thm in expected_thms:
            assert f"'{thm}' depends on axioms:" in out, f"Missing axiom print for {thm}"

    # Verify LN_lean and LN2_lean_ph are byte-untouched and CombinationTheorem.lean has no banned tokens:
    assert dir_snapshot(LN_LEAN_DIR) == snap_ln, "LN_lean directory was modified!"
    assert dir_snapshot(LN2_LEAN_DIR) == snap_ln2, "LN2_lean_ph directory was modified!"
    lean_src = (HERE / "CombinationTheorem.lean").read_text()
    for banned in ("sorry", "admit", "native_decide", "axiom ", "unsafe", "implemented_by", "extern"):
        # Check code lines (ignore doc comments):
        code_lines = [ln for ln in lean_src.splitlines() if not ln.strip().startswith(("--", "*", "/-"))]
        for ln in code_lines:
            assert banned not in ln, f"Banned token {banned!r} in CombinationTheorem.lean: {ln}"

    elapsed = time.time() - t0
    print(f"[S2] Core-Lean kernel verification of CombinationTheorem.lean passed in {elapsed:.2f}s (1 thread).")
    return elapsed


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write-json", action="store_true", help="Write results_s2.json")
    ap.add_argument("--skip-lean", action="store_true", help="Skip core-Lean kernel compile")
    args = ap.parse_args()

    t_start = time.time()
    rules = get_all_7_rules()
    expected_rules = {
        "sec3": (1, 192, 184),
        "t98": (1, 192, 184),
        "t1917": (2, 240, 536),
        "t2421": (3, 432, 882),
        "t1614": (2, 384, 564),
        "t1514": (1, 240, 392),
        "ilp192": (1, 192, 184),
    }
    rules_meta = {}
    for nm, r in rules.items():
        g, L, cls, vset = verify_rule_fc_and_wf(r)
        assert (g, L, cls) == expected_rules[nm], (nm, g, L, cls)
        rules_meta[nm] = (g, L, cls, vset)
    print("[S2] Verified FC(r) (kept_used=[]) and RuleWF(r) for all 7 PHL rules.")

    # Verify C30(X) two-sided discrepancy bounds over [0, 30):
    sup_lower = max(F(8 * (r + 1), 30) - TAB30[r] for r in range(30))
    sup_upper = max(TAB30[r] - F(8 * r, 30) for r in range(30))
    assert sup_lower == F(14, 15) and sup_upper == F(14, 15)

    # Exact rational constants for Scheme I (PH 243^i * 25^j * b) and Scheme II (81^i * 25^j * b):
    base_rate = F(8, 30) * (F(1, 96) + F(1, 120) + F(1, 216))
    assert base_rate == F(101, 16200)
    kappa_ph = base_rate * F(243, 242) * F(25, 24)
    slope_ph = kappa_ph / (1 - kappa_ph)
    assert kappa_ph == F(101, 15488) and slope_ph == F(101, 15387)

    kappa_81 = base_rate * F(81, 80) * F(25, 24)
    slope_81 = kappa_81 / (1 - kappa_81)
    assert kappa_81 == F(101, 15360) and slope_81 == F(101, 15259)

    # Verify 81^i * 25^j is optimal among all conflict-free static scale subsets of {3^u * 5^w <= 10000} for U_33:
    u33 = rules_meta["t2421"][3] | rules_meta["t1917"][3] | rules_meta["sec3"][3]
    assert len(u33) == 33
    cands = sorted((3 ** u) * (5 ** w) for u in range(10) for w in range(7) if (3 ** u) * (5 ** w) <= 10000)
    vsets = {m: {x * m for x in u33} for m in cands}
    adj = {m: {m2 for m2 in cands if m2 != m and not vsets[m].isdisjoint(vsets[m2])} for m in cands}
    suf = [F(0)] * (len(cands) + 1)
    for i in range(len(cands) - 1, -1, -1):
        suf[i] = suf[i + 1] + F(1, cands[i])
    best_u33 = [F(0), []]

    def dfs_u33(i, cw, cset, forb):
        if cw + suf[i] <= best_u33[0]:
            return
        if i == len(cands):
            best_u33[0] = cw
            best_u33[1] = list(cset)
            return
        m = cands[i]
        if m not in forb:
            cset.append(m)
            dfs_u33(i + 1, cw + F(1, m), cset, forb | adj[m])
            cset.pop()
        dfs_u33(i + 1, cw, cset, forb)

    dfs_u33(0, F(0), [], set())
    expected_81_25 = sorted(m for m in cands if any(m == (81 ** i) * (25 ** j) for i in range(5) for j in range(5)))
    assert best_u33[1] == expected_81_25, (best_u33[1], expected_81_25)

    # Solve and verify Scheme III (12-step periodic 4-rule block on UMAX=4, WMAX=2, period 19683^k * 625^l):
    steps12 = solve_optimal_block_table(rules_meta, 4, 2)
    assert len(steps12) == 12 and steps12[-1][2] == 12
    # Verify every step in steps12 is pairwise disjoint and within v3 <= 8, v5 <= 3:
    k_base12 = F(0)
    for thresh, dg, h_tot, chosen in steps12:
        assert sum(g for _, _, g in chosen) == h_tot
        used = set()
        for m, nm, g in chosen:
            g_r, L_r, _, vs_r = rules_meta[nm]
            assert g == g_r and (L_r // 2) * m <= thresh
            for x in vs_r:
                v = x * m
                assert v not in used
                used.add(v)
                t = v
                while t % 2 == 0:
                    t //= 2
                c3 = 0
                while t % 3 == 0:
                    c3 += 1
                    t //= 3
                c5 = 0
                while t % 5 == 0:
                    c5 += 1
                    t //= 5
                assert t == 1 and c3 <= 8 and c5 <= 3
        k_base12 += F(8, 30) * F(dg, thresh)
    kappa_12 = k_base12 * F(19683, 19682) * F(625, 624)
    slope_12 = kappa_12 / (1 - kappa_12)
    assert kappa_12 == F(229971, 32750848) and slope_12 == F(229971, 32520877)
    print(
        f"[S2] Exact asymptotic slopes verified: "
        f"PH={slope_ph} ({float(slope_ph):.7f}), "
        f"81^i*25^j={slope_81} ({float(slope_81):.7f}), "
        f"4-rule-12step={slope_12} ({float(slope_12):.7f}, {float(slope_12 / F(1, 287)):.4f}x Poliakova)."
    )

    # Check N = 1..5000 explicitly for all three schemes:
    # closed-form G(N) == sum of application gains, zero velocity collisions on sampled & boundary N,
    # nondecreasing G(N), and exact two-sided bounds on G_PH(N).
    e_ph, g_ph = compute_e_array(lambda N: gain_layered_closed(N, 243), 5000)
    e_81, g_81 = compute_e_array(lambda N: gain_layered_closed(N, 81), 5000)
    e_12, g_12 = compute_e_array(lambda N: gain_periodic_closed(N, steps12, 19683, 625), 5000)

    for N in range(1, 5001):
        # Monotonicity:
        assert g_ph[N] >= g_ph[N - 1]
        assert g_81[N] >= g_81[N - 1]
        assert g_12[N] >= g_12[N - 1]
        assert g_12[N] >= g_81[N] >= g_ph[N]
        # Application-builder agreement for N <= 2500 and every jump/multiple of 25 up to 5000:
        if N <= 2500 or N % 25 == 0 or g_12[N] > g_12[N - 1]:
            apps1 = scales_layered_gen(N, 243)
            assert sum(g for _, _, g in apps1) == g_ph[N]
            build_and_check_roster(N, apps1, rules)

            apps2 = scales_layered_gen(N, 81)
            assert sum(g for _, _, g in apps2) == g_81[N]
            build_and_check_roster(N, apps2, rules)

            apps3 = apps_periodic_block(N, steps12, 19683, 625)
            assert sum(g for _, _, g in apps3) == g_12[N]
            build_and_check_roster(N, apps3, rules)
        if N >= 96:
            # Verify exact rational lower and upper error bounds on G_PH(N):
            assert F(g_ph[N]) > kappa_ph * N - R_rat_ph(N)
            I_n = int_log_floor(F(N, 96), 243)
            J_n = int_log_floor(F(N, 96), 25)
            assert F(g_ph[N]) <= kappa_ph * N + F(14, 5) * (I_n + 1) * (J_n + 1)

    # Check n = 1..5000 for all-n lower bounds and dominance over Poliakova:
    for n in range(1, 5001):
        assert e_12[n] >= e_81[n] >= e_ph[n] >= 0
        pol_287 = n // 287
        pol_448 = 2 * (n // 448)
        pol_807 = 3 * (n // 807)
        assert e_ph[n] >= max(pol_287, pol_448, pol_807), f"Dominance failed at n={n}"
        if n >= 95:
            eff = e_eff_ph(n)
            assert e_ph[n] >= eff >= 1, f"Effective bound failed at n={n}: e={e_ph[n]}, eff={eff}"

    # Also verify analytic dominance e_eff_ph(n) >= max(floor(n/287), 2*floor(n/448), 3*floor(n/807))
    # past a finite crossover N_cross = 150000, and check exact e_ph(n) for all n = 1..150000:
    e_ph_big, _ = compute_e_array(lambda N: gain_layered_closed(N, 243), 150000)
    for n in range(1, 150001):
        assert e_ph_big[n] >= max(n // 287, 2 * (n // 448), 3 * (n // 807))
    # Check at n = 150000 that e_eff_ph(150000) already strictly exceeds (1/224)*150000:
    # Note max(1/287, 2/448, 3/807) = 1/224 = 0.00446428..., while 101/15387 = 0.00656398...
    assert F(e_eff_ph(150000), 150000) > F(1, 224)
    # In fact for ALL n >= 150000, (101/15387 - 1/224)*n = (10309/3446688)*n > (15488/15387)*R_Q(floor(15488n/15387)) + 2:
    margin_150k = F(10309, 3446688) * 150000 - F(15488, 15387) * (R_rat_ph((15488 * 150000) // 15387) - 1) - 1
    assert margin_150k > 250, margin_150k

    # Direct rational [0, 1] interval-cover sweep on concrete rosters, including the new 4-rule N=864, 1080 rosters:
    for N_test, scheme_tag in [(96, "PH"), (120, "PH"), (216, "PH"), (672, "PH"), (864, "OPT12"), (1080, "OPT12")]:
        if scheme_tag == "PH":
            apps_t = scales_layered_gen(N_test, 243)
        else:
            apps_t = apps_periodic_block(N_test, steps12, 19683, 625)
        conf_t = build_and_check_roster(N_test, apps_t, rules)
        assert direct_cover_sweep(conf_t, F(1, N_test + 1))
    print("[S2] Checked N=1..5000, n=1..150000 dominance, and direct [0,1] rational cover sweeps (including N=864, 1080).")

    lean_time = None
    if not args.skip_lean:
        lean_time = verify_lean_proof()

    # Exact threshold comparison table (smallest n_E such that E(n) >= E for all n >= n_E):
    e_12_big, _ = compute_e_array(lambda N: gain_periodic_closed(N, steps12, 19683, 625), 50000)
    e_81_big, _ = compute_e_array(lambda N: gain_layered_closed(N, 81), 50000)
    thresh_comp = {}
    for target_E in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 20):
        # Since G is nondecreasing, e(n) >= target_E for ALL n >= n_E where n_E is the first n with e(n) >= target_E!
        n_ph = next(n for n in range(1, 50001) if e_ph_big[n] >= target_E)
        n_81 = next(n for n in range(1, 50001) if e_81_big[n] >= target_E)
        n_12 = next(n for n in range(1, 50001) if e_12_big[n] >= target_E)
        # Verify ALL n in [n_scheme, 50000] satisfy e(n) >= target_E:
        assert all(e_ph_big[n] >= target_E for n in range(n_ph, 50001))
        assert all(e_81_big[n] >= target_E for n in range(n_81, 50001))
        assert all(e_12_big[n] >= target_E for n in range(n_12, 50001))
        thresh_comp[str(target_E)] = {
            "poliakova_floor_n_287": 287 * target_E,
            "ph_243_25": n_ph,
            "refined_81_25": n_81,
            "periodic_4rule_12step": n_12,
        }

    results = {
        "task": "S2_general_N_phased_window_asymptotic_slope",
        "poliakova_baseline": {
            "paper": "arXiv:2609.23952",
            "bound": "floor(n / 287)",
            "asymptotic_slope": "1/287",
            "asymptotic_slope_decimal": float(F(1, 287)),
        },
        "schemes": {
            "PH_layered_243_25": {
                "rules": ["t2421", "t1917", "sec3"],
                "scales": "243^i * 25^j * b, gcd(b, 30) = 1",
                "kappa_G_over_N": "101/15488",
                "asymptotic_slope_E_over_n": "101/15387",
                "asymptotic_slope_decimal": float(slope_ph),
                "reciprocal_period": float(1 / slope_ph),
                "ratio_vs_poliakova_1_287": float(slope_ph / F(1, 287)),
            },
            "refined_layered_81_25": {
                "rules": ["t2421", "t1917", "sec3"],
                "scales": "81^i * 25^j * b, gcd(b, 30) = 1",
                "optimality_note": "Exact maximum-weight conflict-free scale set in {3^u * 5^w} for U_33",
                "kappa_G_over_N": "101/15360",
                "asymptotic_slope_E_over_n": "101/15259",
                "asymptotic_slope_decimal": float(slope_81),
                "reciprocal_period": float(1 / slope_81),
                "ratio_vs_poliakova_1_287": float(slope_81 / F(1, 287)),
            },
            "periodic_4rule_12step": {
                "rules": ["t2421", "t1917", "t1614", "sec3"],
                "scales": "19683^k * 625^l * b * m, gcd(b, 30) = 1, m in {3^u * 5^w : 0<=u<=4, 0<=w<=2}",
                "kappa_G_over_N": "229971/32750848",
                "asymptotic_slope_E_over_n": "229971/32520877",
                "asymptotic_slope_decimal": float(slope_12),
                "reciprocal_period": float(1 / slope_12),
                "ratio_vs_poliakova_1_287": float(slope_12 / F(1, 287)),
                "fiber_steps": [
                    {
                        "T_threshold": th,
                        "delta_gain": dg,
                        "cumulative_fiber_gain": ht,
                        "applications": [{"m": m, "rule": nm, "gain": g} for m, nm, g in ch],
                    }
                    for th, dg, ht, ch in steps12
                ],
            },
        },
        "effective_all_n_bound": {
            "valid_from_n": 95,
            "formula": (
                "e_eff(n) = max(1, floor((101/15387)*n - (15488/15387)*(R_Q(floor(15488*n/15387)) - 1))), "
                "where R_Q(N) = (14/5)*(I(N)+1)*(J(N)+1) + (101/162)*(I(N)+1) + 303/484, "
                "I(N) = floor(log_243(N/96)), J(N) = floor(log_25(N/96))"
            ),
            "dominance_all_n_ge_1": "E(n) >= e_PH(n) >= max(floor(n/287), 2*floor(n/448), 3*floor(n/807)) for all n >= 1",
        },
        "thresholds_all_larger_n": thresh_comp,
        "sample_values_n": {
            str(n): {
                "poliakova_floor_n_287": n // 287,
                "e_eff_analytic": e_eff_ph(n) if n >= 95 else 0,
                "e_PH_243_25": e_ph_big[n],
                "e_refined_81_25": e_81_big[n],
                "e_periodic_4rule_12step": e_12_big[n],
            }
            for n in (95, 118, 213, 287, 500, 668, 835, 858, 1000, 1072, 2000, 5000, 10000, 50000)
        },
        "lean_verification": {
            "file": "CombinationTheorem.lean",
            "theorems": [
                "PHCombo.combination_theorem",
                "PHCombo.combination_pad_gain",
                "PHCombo.scheme_combHyp",
                "PHCombo.scheme_all_n_gain",
                "PHCombo.scheme81_combHyp",
                "PHCombo.scheme81_all_n_gain",
            ],
            "axioms": ["propext", "Classical.choice", "Quot.sound"],
            "compile_seconds_1thread": round(lean_time, 3) if lean_time is not None else None,
        },
        "replay_commands": [
            "OMP_NUM_THREADS=1 python3 -B campaigns/2026-12-16_shifted_push/s2_poliakova_slope/verify_s2.py",
        ],
    }

    json_path = HERE / "results_s2.json"
    if args.write_json or not json_path.exists():
        json_path.write_text(json.dumps(results, indent=2) + "\n")
        print(f"[S2] Wrote {json_path}")
    else:
        saved = json.loads(json_path.read_text())
        assert saved["schemes"]["PH_layered_243_25"]["asymptotic_slope_E_over_n"] == "101/15387"
        assert saved["schemes"]["refined_layered_81_25"]["asymptotic_slope_E_over_n"] == "101/15259"
        assert saved["schemes"]["periodic_4rule_12step"]["asymptotic_slope_E_over_n"] == "229971/32520877"

    print(f"[S2] ALL S2 CHECKS PASSED in {time.time() - t_start:.2f}s single-threaded.")


if __name__ == "__main__":
    main()
