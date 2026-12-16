# Verifying the eleven-case theorem

Run the commands from this directory. The [main statement](README.md) and [definition of a gap](Eleven/Gaps.lean) use ordinary time. Some proofs and the contact programs scale both time and phase by eight. For instance the common distance $23/7$ in a scaled calculation means $23/56$ lap.

## Proofs

~~~sh
bash check_lean.sh
bash check_lean.sh --fresh
bash check_lean.sh --deep
~~~

Each command does a clean build. Choose one. The driver [check_lean.sh](check_lean.sh) sets up an isolated temporary directory, compiles the modules in dependency order and prints the axioms for the principal statements. The second command also replays [All.lean](All.lean) with `leanchecker --fresh -v All`. The third does both and sends the exported proof terms to another implementation of the kernel, Nanoda.

The build here used Lean 4.36.0 and the existing mathlib build under [Atlas](../../lean/Atlas). [lean_env.sh](lean_env.sh) accepts a path to the Lean executable in `LEAN_BIN` and a Lake project with the compatible built packages in `MATHLIB_PROJECT`. Fresh replay needs `leanchecker`. The deep run needs `leanexport` and `nanoda_bin` on the executable path too. The [Nanoda configuration](nanoda.json) rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

The final clean `--deep` run, including the stronger fixed shift, took 633 seconds here. The fresh Lean replay passed and Nanoda reported `Checked 11865 declarations with no errors`. The exported names are listed in [the driver](check_lean.sh). The count includes the imported declarations used by those proofs.

| Where to read the statement | What the proof checks |
|---|---|
| [Eleven.lean](Eleven.lean) | Existence and the primitive two-gap theorem for every ordered coprime pair |
| [Adjacent.lean](Adjacent.lean) | The explicit neighbor, the whole-gap bound $>7/24$, near endpoint $>5/16$, and chosen time $\ge23/56$ |
| [Further.lean](Further.lean) | For every blocked pair except $(1,2)$, the time $s+11/(20H)$ is in the adjacent gap and gives $>17/40$ |
| [Seven/Combine.lean](Seven/Combine.lean) | The real-speed conclusion on the oriented lift outside $(1,2)$ when there is an integer blocker, and the width test whenever three distinct blockers exist |
| [Uniqueness.lean](Uniqueness.lean) | Uniqueness up to symmetry when blocked, identical blocker lists, and a common choice for every tie |
| [Example.lean](Example.lean) | The 49,704 count, the global optimum and the two optimal times modulo a period |
| [Compression.lean](Compression.lean) | A fixed subset of 38 suffices at all times for every common clearance above $1/4$ lap in that example |

No proof calls an external search or imports a numerical result from disk. The small witness table is Lean data whose entries and coverage are checked inside the proof. The proofs use neither `sorry` nor `native_decide`.

The improvements to $>19/56$ and $>11/32$, sharpness arguments, asymptotic analysis including the choice of side, general logarithmic selection theorem and classification of nonprimitive cases are separate mathematical arguments. The accompanying exact programs check the finite parts and examples. The table above specifies the scope of formal verification.

## Arithmetic checks

~~~sh
bash check_data.sh
bash check_data.sh --pairs
bash check_data.sh --slow
bash check_data.sh --audit
~~~

The [data driver](check_data.sh) uses a modern Python 3 with its standard library and a C++17 compiler supporting 128-bit integers. Override `CXX` to choose the compiler. The earlier inputs are [hard.txt](../2026-12-15_primitive_two_gap/hard.txt) and [witnesses.txt](../2026-12-15_two_gap/witnesses.txt). None of these programs is needed for Lean.

Each command runs the basic checks. These regenerate the 338 certificates, recover the original eleven cases, check the floor sums and fixed subsets, verify the solver examples and both sharpness sequences in [sides.py](sides.py), and test the dilation obstructions. The direct C++ check [neighbors.cpp](neighbors.cpp) enumerates every left contact for the 58,185 residual pairs in the [sharp-bound proof](ADJACENT.md#5-finite-complement-and-reproducibility). The [exact output](neighbors.txt) counts 220,321,776 components. It includes both orientations of 16,777 pairs with blockers, 318,986 blocker incidences, and the seven exceptional rows.

The two interval programs and `audit.cpp` use the earlier time $p_0$ from [the jump proof](SEVEN.md). The solver and its pairwise comparisons use the stronger $p$ from [the fixed-time proof](SIDES.md). The gap and its start are identical.

[windows.py](windows.py) reproduces the [separate width tests](WINDOWS.md) on all 8,087 earlier inputs. This is included in the basic run.

Each flag adds one comparison.

* **`--pairs`** compares individual solver outputs with direct enumeration for all 58,185 pairs. [direct_pairs.cpp](direct_pairs.cpp) streams every longest interval, both its neighbors and its full blocker list to [compare_pairs.py](compare_pairs.py). For a nonempty list the comparison checks both orientations, every speed in order, the prescribed neighbor and all three achieved margins. A response indicating no blocker is checked against both lists.
* **`--slow`** repeats the sharp-bound computation with [neighbors.py](neighbors.py). It builds the gaps by successive rational interval intersections. This uses a different algorithm from the C++ left contacts. The two summaries must agree line for line.
* **`--audit`** stress-tests the analysis on all ordered coprime pairs of height $H=4a+2b\le12{,}000$. It first uses [audit.cpp](audit.cpp) to scan the full period, then [audit_solver.py](audit_solver.py) to repeat the pair census from four possible contacts, the seven exceptions and Euclidean floor sums. This second comparison is of aggregate counts and the maximum.

The combined basic and `--pairs` checks passed in 71 seconds here. The independent interval-intersection run took about 47 minutes and matched all 17 lines in [neighbors.txt](neighbors.txt). The direct full-period audit took about 33 minutes. The second census took under four minutes. These times are observations on this machine.

## What the larger census found

The [direct census](audit.txt) inspected 5,471,581 pairs and 39,786,329,862 components. It found two reflected longest intervals modulo a period on every input. Exactly 2,056,722 pairs had blockers. The largest list had 81 members at $(198,5561)$. Of the 4,113,444 blocked longest intervals, 4,079,890 were in the analytic ranges of the sharp-bound proof. The other 33,554 occur in its finite complement. The [solver census](solver_audit.txt) agrees on the number of pairs with blockers and the maximum, and gives the number of pairs for each list size. Of these pairs, 1,575,471 had at least three blockers.

The census is a test of the formulas. All-height coverage comes from the analytic reductions and the bounded proofs.
