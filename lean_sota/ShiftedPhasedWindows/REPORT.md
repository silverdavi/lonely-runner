# LN2_lean_ph: kernel checks of track PH's finite facts

The track agent could not write this file (the harness refused the write) and returned the text instead; the orchestrator saved it unchanged apart from this note.

Track `campaigns/2026-12-08_unified_theory/LN2_lean_ph/`, 8 December 2026.

Toolchain and scope:
- Lean 4.33.0 (commit 5da8a13c67369827303c441170d2f4051339df4c), core Lean only (no Std, no Mathlib).
- Time is rational in every formal statement, because core Lean has no reals.
- LN's library `LN_lean/LNCover.lean` (sha256 4a99f1d0…b9de) is used unchanged. It is compiled from its own directory into a scratch build directory.
- Nothing in `LN_lean/` or `PH_phased_window/` was edited. The LN_lean directory listing is byte-identical before and after, and no `__pycache__`, `.olean` or `.ilean` files exist there. PH's Python modules were imported with `-B` and `sys.dont_write_bytecode`.

Labels:
- **PROVED**: a Lean theorem checked by the kernel; axioms only `propext`, `Classical.choice`, `Quot.sound`.
- **CHECKED (Python)**: exact rational computation in Python, not Lean.
- **INFORMAL**: argued on paper (here or in PH), not formalized.

## 0. Results

| PH claim | Lean theorem(s) | Status |
|---|---|---|
| E(213) ≥ 3: 24→21 at N = 216 | `PHRoster216.E213_ge_3 : GainQ 213 3`; `ph216_cover : QCover ph216 (1/217)`; `ph216_def`, `ph216_scheme`, `ph216_combHyp` | PROVED (rational t) |
| E(118) ≥ 2: 19→17 at N = 120 | `PHRoster120.E118_ge_2`; `ph120_cover : QCover ph120 (1/121)` | PROVED |
| E(95) ≥ 1: 9→8 (Thm 7 version) at N = 96 | `PHRoster96.E95_ge_1`; `ph96_cover : QCover ph96 (1/97)` | PROVED; roster equals LN's `pol95` (CHECKED) |
| Threshold E ≥ 4 at n = 668 (N = 672: 24→21 at scale 1, 9→8 at scale 7) | `PHRoster672.E668_ge_4`; `ph672_cover : QCover ph672 (1/673)` | PROVED |
| Threshold E ≥ 5 at n = 835 (N = 840: 24→21 at scale 1, 19→17 at scale 7) | `PHRoster840.E835_ge_5`; `ph840_cover : QCover ph840 (1/841)` | PROVED |
| Hypotheses of the combination lemma other than FC, at these five N | `phN_combHyp : CombHyp N (scheme N)` | PROVED |
| FC(r) (§2.1) for the six Table 1 rules and ilp192 | `PHL.fc_t1917`, `fc_t2421`, `fc_sec3`, `fc_t98`, `fc_t1614`, `fc_t1514`, `fc_ilp192` | PROVED |
| "classes" 536/882/184/184/564/392 (ilp192: 184) | `PHL.classes_*` | PROVED |
| Hand proofs of FC(19→17), FC(24→21) (§2.2) | `hand_proofs.py`: 44 claims; all 19 and all 24 coefficients treated | CHECKED (Python) |
| G(10³…10⁶) = 5, 66, 654, 6521; threshold table (§2.3) | `PHSchemeGain.G_values`, `thresholds_exact` | PROVED (arithmetic of the construction); "for all n ≥ n_E" INFORMAL |
| §2.4(a): k = 119 (118/119), k = 215 (213/215), strict variant k = 120 (59/60) | `PHConsequences.fail_k119`, `fail_k215`, `strict_k120`; `phN_pad`, `phN_pad_fails` | PROVED (rational t, any padding); line fractions INFORMAL |
| §2.6: E(5) ≥ 4/15, E(6) ≥ 1/2, E(7) ≥ 14/25, E(8) ≥ 1, E(9) ≥ 45/58, E(10) ≥ 2/7 | `PHSmallN.s5_gain`, `s6b_gain`, `s7_gain`, `s8_gain`, `s9_gain`, `s10_gain`, plus `s5m`, `s6`, each with `_cover` and `_attain` | PROVED |
| Combination lemma for general N; E_n ≥ e(n) for all n; κ = 101/15488; e(n)/n → 101/15387 | — | INFORMAL (not formalized) |

**Discrepancies with PH's report: none** (§8).

## 1. Formal statements

**Conventions**, from LN:
- `structure Runner where v : Nat; s : Rat` is the runner at v t − s, so PH's phase b equals s.
- `nd x = min (x − ⌊x⌋) (⌊x⌋ + 1 − x)` is ‖x‖.
- A rule runner `⟨x, α, β⟩` has phase b = α + βδ.

```lean
def QCover (sys : List Runner) (δ : Rat) : Prop :=
  ∀ t : Rat, ∃ r ∈ sys, nd ((r.v : Rat) * t - r.s) ≤ δ
def GainQ (n : Nat) (E : Rat) : Prop :=
  ∃ sys : List Runner, sys.length = n ∧ (sys.map Runner.v).Nodup ∧ (∀ r ∈ sys, 0 < r.v) ∧
    QCover sys (1 / ((n : Rat) + 1 + E))
```

- `QCover sys δ` says L^b(sys) ≤ δ over rational times.
- `GainQ n E` is PH's "E(n) ≥ E" (some n-speed system has L^b ≤ 1/(n+1+E)) with rational time.

```lean
structure RR where x : Nat; α : Rat; β : Rat
structure Rule where R : List Nat; S : List RR; A : List RR
def Rule.qs (r : Rule) : List Nat := r.R ++ r.S.map RR.x
def Aligned (q k : Nat) (y : RR) : Prop := ∃ m : Int, ((y.x * k : Nat) : Rat) / (q : Rat) - y.α = (m : Rat)
def zlo (q : Nat) (y : RR) : Rat := (y.β - 1) * (q : Rat) / (y.x : Rat)
def zhi (q : Nat) (y : RR) : Rat := (y.β + 1) * (q : Rat) / (y.x : Rat)
def FC (r : Rule) : Prop :=
  ∀ q ∈ r.qs, ∀ k : Nat, k < q → Nat.gcd k (q / 2) = 1 →
    ∀ z : Rat, -1 ≤ z → z ≤ 1 →
      ∃ y ∈ r.S ++ r.A, Aligned q k y ∧ zlo q y ≤ z ∧ z ≤ zhi q y
```

**FC against §2.1.** §2.1 says: for every q ∈ R ∪ S and every k mod q with gcd(k, q/2) = 1, the runners x ∈ S ∪ A with x·k/q ≡ α_x (mod 1) have closed intervals [(β_x−1)q/x, (β_x+1)q/x] that cover [−1, 1]. `FC` says the same thing, clause by clause. Three remarks:
- "k mod q" is taken as the representatives 0 ≤ k < q. PH notes that both conditions depend only on k mod q.
- z ranges over rationals. Since the endpoints are rational, a finite union of closed intervals that contains every rational of [−1, 1] contains [−1, 1] (INFORMAL, one line).
- Only runners of S ∪ A may be used, with no kept base runner. This is the plain check, and all seven rules pass it, consistent with PH's "kept used = []".

**Roster and scheme**, verbatim from `PHLib.lean`, abridged:
- `actOn δ r s v`:
  - `some none` if v = x·s with x ∈ R (removed);
  - `some (some (α + βδ))` if v = x·s with x ∈ S or x ∈ A;
  - `none` otherwise.
- `roster N apps` lists v = 1..2N. The first application acting on v decides; otherwise even v is kept at phase 0 and odd v is absent. Phases are reduced mod 1.
- `isScale s := s % 2 == 1 && Nat.gcd (stripPow 25 s (stripPow 243 s s)) 30 == 1`. These are PH's scales s = 243^i·25^j·b with gcd(b, 30) = 1.
- `schemeApps r3 r2 r1 N` goes through the scales s with 192s ≤ 2N. It applies r3 (24→21) if 432s ≤ 2N, else r2 (19→17) if 240s ≤ 2N, else r1 (9→8).
- `scheme N := schemeApps t2421 t1917 sec3 N`.

```lean
def velSet (a : Rule × Nat) : List Nat := ((a.1.R ++ a.1.S.map RR.x) ++ a.1.A.map RR.x).map (· * a.2)
def Rule.L (r : Rule) : Nat := r.qs.foldl max 0
def CombHyp (N : Nat) (apps : List (Rule × Nat)) : Prop :=
  (∀ a ∈ apps, ((∀ q ∈ a.1.qs, q % 2 = 0) ∧ ∀ y ∈ a.1.A, y.x % 2 = 1) ∧
    a.2 % 2 = 1 ∧ a.1.L * a.2 ≤ 2 * N) ∧
  apps.Pairwise fun a b => ∀ v ∈ velSet a, v ∉ velSet b
```

`CombHyp` holds exactly the hypotheses of PH's lemma (§2.1) other than FC: rule shape, odd scales, L·s ≤ 2N, pairwise disjoint velocity sets.

## 2. Rosters (task 1)

| N | scheme | n | E | δ | max speed | nonzero phases | arcs on [0,1] | chain | segments | checker | check time / peak |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 96 | 9→8 (`sec3`) at 1 | 95 | 1 | 1/97 | 190 | 8 | 9181 | 5225 | 3 | LN `segR` | 16 s / 1.0 GB |
| 120 | 19→17 at 1 | 118 | 2 | 1/121 | 238 | 17 | 14058 | 7917 | 4 | LN `segR` | 25 s / 1.0 GB |
| 216 | 24→21 at 1 | 213 | 3 | 1/217 | 430 | 21 | 45945 | 26054 | 11 | LN `segR` | 76 s / 1.1 GB |
| 672 | 24→21 at 1, 9→8 at 7 | 668 | 4 | 1/673 | 1342 | 29 | 450238 | 263736 | 106 | `PHL.segN` | 176 s / 1.75 GB |
| 840 | 24→21 at 1, 19→17 at 7 | 835 | 5 | 1/841 | 1678 | 38 | 702159 | 413170 | 166 | `PHL.segN` | 291 s / 2.5 GB |

**Exact statement at N = 216** (PROVED): `PHRoster216.E213_ge_3 : GainQ 213 3`, witnessed by the explicit list `ph216`. The 213 listed phased speeds are distinct, positive and all ≤ 430. They form a closed 1/217-cover at every rational time, so E(213) ≥ 3 in rational-time form. Supporting theorems:
- `ph216_scheme : scheme 216 = [(t2421, 1)]`
- `ph216_def : roster 216 (scheme 216) = ph216`
- `ph216_speeds` (the full speed list), `ph216_length`, `ph216_nodup`, `ph216_pos`, `ph216_maxspeed : ∀ r ∈ ph216, r.v ≤ 430`
- `ph216_cover : QCover ph216 (1/217)`, `ph216_combHyp`

The N = 216 roster consists of:
- all even speeds 2..432 except R = {4,16,20,36,40,64,72,240,384,432};
- the added odd speeds 3, 5, 9, 15, 27, 45, 81.

Its nonzero phases:

| speeds | phase | as α + βδ |
|---|---|---|
| 12, 24, 48, 96, 192 | 108/217 | 1/2 − δ/2 |
| 60, 108, 120, 216 | 109/217 | 1/2 + δ/2 |
| 8, 128 | 1/217 | δ |
| 80, 144 | 216/217 | −δ |
| 32 | 3/434 | 3δ/2 |
| 3, 45, 81 | 163/217 | 3/4 + δ/4 |
| 5, 9 | 325/434 | 3/4 − δ/4 |
| 15, 27 | 3/4 | 3/4 |

The N = 120 and N = 96 rosters:
- **N = 120:** all even speeds 2..240 except {8,32,36,40,72,180,192,240}, plus 3, 9, 27, 15, 45, 135. Phases:
  - 60/121 for 12, 24, 48, 60, 96, 108, 120;
  - 1/121 for 16, 64, 80;
  - 2/121 for 216;
  - 181/242 for 3, 9, 27;
  - 30/121 for 15, 45, 135.
- **N = 96:** all even speeds 2..192 except {8, 32, 192}. Phases: 48/97 for 12, 24, 48, 96; 1/97 for 16, 64; 3/4 for the added 3 and 9.

Every roster file also proves:
- `phN_nodup`, `phN_pos`, `phN_length`, `phN_maxspeed`;
- `phN_pad (X) : QCover (phN ++ X) (1/(N+1))`;
- `phN_pad_fails (X) : ∀ t : Rat, ∃ r ∈ phN ++ X, nd (v t − s) < 1/N`.

**How the covers are proved.**
- The generator lists all closed arcs {t : |v t − b − j| ≤ δ} that meet [0, 1] and takes a greedy chain of them covering [0, 1].
- It packs the (runner, j) pairs into big natural numbers, in segments of 2500.
- Each segment is a separate `decide +kernel` of a Boolean checker. A soundness theorem threads "every rational t in [start, reach) is covered" through the segments.
- LN's `all_of_unit` and `near_shift` extend the result to every rational t by periodicity.
- For N = 96, 120, 216 the checker is LN's `segR`/`segR_sound`, unchanged. The integer presentations are D = 388, R = 4; D = 242, R = 2; and D = 868, R = 4.
- For N = 672 and 840, LN's checker cost about 17 s and 2 GB per segment, so `PHSeg.lean` adds `segN`, which runs at about 1.7 s per segment:
  - Nat-only arithmetic (explicit `Nat.add/mul/sub/div/mod/ble`);
  - two-level runner lookup, in blocks of 26;
  - the chain covers [1, 2] (arcs around j + v), so every endpoint is a natural number.
- `narc_eq` proves that segN's arcs are exactly LN's `iarc`. `segN_sound` and `fails_of_coveredFrom1` are proved in Lean from LN's lemmas.
- The checkers do not need sortedness of the chain and do not check it.

**Data faithfulness.** The kernel proves `phN_def` (explicit list = `roster N (scheme N)` on the Lean rule data). Python (`gen_ph.py`) additionally checks, for every N:
- the Lean-builder mirror equals PH's `combo_proof.build`, with the same speeds and phases (mod 1);
- `scales_layered` agrees;
- `phcore.cover_check` passes;
- the Python mirror of the Lean checker passes;
- the N = 96 roster equals LN's `pol95` (95 runners, same speeds, same phases mod 1).

## 3. FC(r) (task 2)

| rule | \|R\|,\|S\|,\|A\| | g | L | classes (PROVED) | q-chunks |
|---|---|---|---|---|---|
| 9→8 Thm 7 (`sec3`) | 3,6,2 | 1 | 192 | 184 | 1 |
| 9→8 Table 1 (`t98`) | 3,6,2 | 1 | 192 | 184 | 1 |
| 19→17 (`t1917`) | 8,11,6 | 2 | 240 | 536 | 3 |
| 24→21 (`t2421`) | 10,14,7 | 3 | 432 | 882 | 6 |
| 16→14 (`t1614`) | 5,11,3 | 2 | 384 | 564 | 4 |
| 15→14 (`t1514`) | 7,8,6 | 1 | 240 | 392 | 2 |
| `ilp192` (§2.5) | 3,6,2 | 1 | 192 | 184 | 1 |

**Checker.**
- `fcB` works per (q, k) with gcd(k, q/2) = 1. Alignment is tested as "denominator of x·k/q − α is 1". The aligned intervals then go through a sorting-free cover fixpoint `coverIvB` on [−1, 1].
- `fcB_sound : fcB r = true → FC r`.
- The check is split into q-chunks (`FCon`, `fcOnB_sound`, `fc_of_fcon`). This cut peak memory from 2.6 GB to 0.9 GB. All seven rules take 60 s.
- `nClasses r` counts the pairs (q, k) with q ∈ R ∪ S, 0 ≤ k < q and gcd(k, q/2) = 1.

**Data.** R, S, A are identical to `rule_verify.poliakova_rules()` (α equal mod 1) and to `rule_proof.py`'s ilp192 literal. Sizes, g and L match PH's §2.2 table. 19→17 and 24→21 also match the explicit listing in §2.2.

**Hand proofs** (CHECKED, `hand_proofs.py`). For each of the 44 claims, the script checks:
- the runner belongs to S or A, with the stated phase;
- the congruence holds for every admissible k in the stated class (k ≡ 1 or 3 mod 4);
- the stated interval is exact;
- the stated intervals cover [−1, 1] for every class;
- all 19 (respectively 24) coefficients are treated.

Result: no problems.

## 4. Small n (task 3)

Proof method:
- `_cover : QCover s L` comes from LN's `isysCheck`/`fails_of_isysCheck`.
- `_attain : ∀ r ∈ s, L ≤ nd (r.v · t* − r.s)` holds at PH's t*, so L^b of each system is exactly L over rational t.
- `_gain : GainQ n E` with E = 1/L − n − 1.

| system (PH label) | speeds | L | t* | E |
|---|---|---|---|---|
| `s5` (D 2.3(a)) | 1..5 | 15/94 | 125/188 | 4/15 |
| `s5m` (PH MILP) | 1..5 | 15/94 | 173/470 | 4/15 |
| `s6` (D's phases) | 1..6 | 9/67 | 97/134 | 4/9 |
| `s6b` | 2,3,4,5,6,8 | 2/15 | 1/15 | 1/2 |
| `s7` | 1..7 | 25/214 | 189/214 | 14/25 |
| `s8` | 1..8 | 1/10 | 1/2 | 1 |
| `s9` | 1..9 | 58/625 | 58/625 | 45/58 |
| `s10` | 1..10 | 7/79 | 72/79 | 2/7 |

The systems come from `small_n_certificates.py::RECORDS`. The phases of s7, s8 and s9 equal those printed in PH §2.6. Attainment was easy and is proved for all eight.

## 5. Further finite facts (task 4)

**`Consequences.lean`** (§2.4(a), rational time, any padding runners with any speeds and phases):
- `fail_k119 (X) (hX : X.length = 1)`: `(ph120 ++ X).length = 119 ∧ ¬ ∃ t : Rat, ∀ r ∈ ph120 ++ X, 1/120 ≤ nd (r.v t − r.s)`.
- `fail_k215 (X) (hX : X.length = 2)`: the same with 215 runners and 1/216.
- `strict_k120 (X) (hX : X.length = 2)`: `(ph120 ++ X).length = 120 ∧ ¬ ∃ t : Rat, ∀ r ∈ ph120 ++ X, 1/121 < nd (r.v t − r.s)`. No t strictly clears 1/(k+1); this is PH's strict variant, with o = G(120) = 2.
- `ph672_pad_fails` and `ph840_pad_fails` give the same at k = 671 and k = 839.

**`SchemeGain.lean`:**
- Definitions: `gain r = |R| − |A|` and `G N = Σ gain` over `scheme N`. This is PH's G, since a scale contributes 1, 2 or 3 according as 192s, 240s or 432s ≤ 2N.
- `gains`: g = 1, 2, 3 for 9→8, 19→17 and 24→21.
- `G_values : G 1000 = 5 ∧ G 10000 = 66 ∧ G 100000 = 654 ∧ G 1000000 = 6521`.
- `thresholds_exact`: for every (E, n_E) in PH's table (1,95), (2,118), (3,213), (4,668), (5,835), (6,1050), (7,1241), (8,1312), (9,1503), (10,1550), (20,2788), `G (n_E + E) = E ∧ ∀ N, E ≤ G N → n_E + G N ≤ N`.
  - N ≤ 3000 is checked by evaluation. Larger N follow from the proved bound `G_le : G N ≤ 3 (2N/192 + 1)`.
  - So the scheme at N = n_E + E has n_E speeds and gain E, and no N gives fewer than n_E speeds with gain ≥ E. The thresholds are the exact minima of the construction, matching PH's audit.

## 6. What remains informal

1. **Real time.** Every theorem quantifies over rational t (and FC over rational z). The covering sets are finite unions of closed arcs with rational endpoints, so covering every rational point means covering everything.
2. **The reduction/combination lemma** (FC ⇒ closed 1/(N+1)-cover for every N), and therefore:
   - "E_n ≥ E for all n ≥ n_E", which also needs G to be nondecreasing;
   - E_n ≥ e(n), κ, e(n)/n → 101/15387, and the explicit error bound.

   The five rosters above are checked directly by covering certificates and do not depend on the lemma. Note that padding lowers the certified gain, so each n in the "for all n" statements needs its own N.
3. **The light-line structure of §2.4:** n_1(T), the line fractions 118/119, 213/215, 59/60 and 1 − κ, and the choice of padding speeds Q, Q², ….
4. **Faithfulness of the Lean data to PH's code and text.** This is checked in Python by `gen_ph.py` and `hand_proofs.py`, not in Lean. Inside Lean, the rosters are proved equal to the Lean builder applied to the Lean rule data.
5. **Small n:** these are lower bounds on E(n). Attainment gives the exact L^b of each listed system, not the optimum over all systems.

## 7. Verification

- **`check.sh`.** It records `lean --version`, the sha256 of every file, and a grep for `sorry|admit|native_decide|axiom|unsafe|implemented_by|extern` (no matches). It then compiles LNCover (from inside `../LN_lean`, writing only to the build directory), PHLib, PHRules and PHSeg, then each instance file. Every step uses `nice -n 19` and `-j 1`, polls peak RSS, and has a 6 GB guard. The receipt is in `verification.txt`.
- **Final run** (15:50–16:01 UTC, load ≈ 3.8; every exit status 0):

  | step | wall | peak RSS |
  |---|---|---|
  | LNCover | 4.0 s | 0.55 GB |
  | PHLib, PHRules, PHSeg | ≈1 s each | — |
  | FCRules | 59.7 s | 0.90 GB |
  | SchemeGain | 36.4 s | 2.26 GB |
  | SmallN | 2.0 s | — |
  | Roster96 | 16.2 s | — |
  | Roster120 | 25.4 s | — |
  | Roster216 | 76.1 s | 1.14 GB |
  | Consequences | 1.0 s | — |
  | Roster672 | 175.6 s | 1.75 GB |
  | Roster840 | 291.3 s | 2.49 GB |
  | **total** | **11.5 min** | |

- **Axioms.** `#print axioms` (in the receipt) gives `[propext, Classical.choice, Quot.sound]` for every listed theorem. There is no `sorryAx` and no `Lean.ofReduceBool`.
- **Post-run receipts**, appended to `verification.txt` by a scratch helper that is not in the repo; every command is recorded verbatim:
  - `python3 -B gen_ph.py --out <fresh> all` (47.7 s): all 8 generated .lean files are byte-identical.
  - `hand_proofs.py`: no problems.
  - The ph96 vs pol95 comparison passes.
  - leanchecker replay, run as `LEAN_PATH=$BUILD leanchecker M` one module at a time (the same command as check.sh's `LEANCHECK=1`), exit 0 for all 13 modules:

    | module | replay time | peak RSS |
    |---|---|---|
    | FCRules | 59.5 s | — |
    | SchemeGain | 31.4 s | — |
    | Roster96 | 15.2 s | — |
    | Roster120 | 21.3 s | — |
    | Roster216 | 72.7 s | — |
    | Roster672 | 149.6 s | — |
    | Roster840 | 258.2 s | 2.41 GB |
    | others | ≈1 s each | — |

  - LNCover's sha256 is unchanged.
- **Build products** are `.olean` files in `/tmp/claude-0/-home-user-LRC-research/8c49b691-79bd-5b5e-b0eb-bf71df8e9827/scratchpad/ln2/build_final/`, not in the repository.

## 8. Comparison with PH's report

Everything matches:
- the seven rules' data, sizes, g and L;
- the class counts;
- FC valid for every rule, including the plain check;
- the hand proofs;
- the layered scheme and rosters at N = 96, 120, 216, 672, 840: scales, speeds and phases equal `combo_proof.build`;
- E = 1, 2, 3, 4, 5 at n = 95, 118, 213, 668, 835;
- G(10³…10⁶);
- all 11 thresholds, as exact minima;
- the §2.4 counts (213 + 2 = 215, 118 + 1 = 119, 118 + 2 = 120);
- all six small-n records (L, t*, E, phases).

Observations, not discrepancies:
- **(a)** The N = 216 roster's largest speed is 430, not 432, because 432 ∈ R is removed; PH says "all ≤ 2N".
- **(b)** PH's "about 5% of the rows carry nonzero phases" fits large N (4.3% at N = 672, 4.6% at N = 840). The small rosters have more: 8.4%, 14.4% and 9.9% at N = 96, 120, 216.
- **(c)** Every q of every rule is divisible by 4, so k is odd, as the hand proofs state.

## 9. Files

All in `/home/user/LRC-research/campaigns/2026-12-08_unified_theory/LN2_lean_ph/`:

| file | contents |
|---|---|
| `PHLib.lean` | hand-written library: rules, FC, `fcB` and its soundness, roster, scheme, `CombHyp`, `QCover`, `GainQ`, padding lemmas |
| `PHSeg.lean` | the Nat segmented checker `segN` and its soundness |
| `PHRules.lean` | generated: the 7 rules and `scheme` |
| `FCRules.lean` | generated: FC proofs and class counts |
| `SmallN.lean` | generated: small-n systems |
| `Roster96.lean`, `Roster120.lean`, `Roster216.lean` | generated rosters (LN checker) |
| `Roster672.lean`, `Roster840.lean` | generated rosters (`segN`; 1.8 MB and 2.8 MB, regenerable byte-identically in ≈45 s) |
| `Consequences.lean` | hand-written: §2.4(a) statements |
| `SchemeGain.lean` | hand-written: G(N) and thresholds |
| `gen_ph.py` | generator and Python cross-checks (`python3 -B gen_ph.py [--out DIR] [targets]`) |
| `hand_proofs.py` | exact check of PH's written hand proofs |
| `check.sh` | `LEAN=… BUILD=… [LEANCHECK=1] bash check.sh` |
| `verification.txt` | receipt |

REPORT.md was not written because the harness refused it; this appendix is the report.
