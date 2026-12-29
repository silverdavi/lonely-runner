# Lonely runners at equality and with shifted starts

David H. Silver · 29 December 2026 · [Paper](main.pdf) · [LaTeX](main.tex) · [References](analysis/reference_audit.md) · [Verification record](repro/verification/README.md) · [Release notes](RELEASE_NOTES_v5.0.0.md) · [Version DOI](https://doi.org/10.5281/zenodo.25771794)

Speeds one and two leave the observer a third of a lap at two instants. A small head start for the second runner opens one contact and closes the other. The question of what survives at equality leads from ordinary starts to the quotient by the speed vector.

## Reading the claims

| Section | Result | Evidence |
|---|---|---|
| [2](parts/ordinary.tex) | A two-clock contact count and a finite alternative for Gaussian slopes | Mathematical proofs. The Gaussian test concerns positivity of the infimum. |
| [3](parts/ordinary.tex) | Arbitrary-step replacements, stability, sparse relations, pair heights and vacancy | Proposition 3.1 has a finite-range proof. The proposed extensions and the $0.565/k$ estimate have additional hypotheses. |
| [4](parts/spectra.tex) | Sharp uniform fixed-core cutoffs and consequences at common starts | Lean 4 for the cutoffs. The paper explains the exclusions and gives the mathematical consequences. |
| [5](parts/shifted.tex) | Distinct-speed shifted covers and floor estimates | Integer and rational calculations. The two asymptotic computations share the rule data and the earlier baseline. |
| [6](parts/complexity.tex) | All starts free at the conjectured threshold | Mathematical proof. A single output uses repeated speeds. The distinct-speed reduction uses parity. |
| [7](parts/geometry.tex) | Translated containment, sharp dilation and bounded classes | Lean 4 for the example and the two bounded statements. Further families and dimension five use mathematical proofs and external enumerations. |

## Rebuild the paper

Use Python 3.11 or later, Bash, latexmk, pdfLaTeX and BibTeX with a full TeX Live installation. From this directory run

```sh
bash run_all.sh
```

The script checks the exact transcripts in [data/raw](data/raw/), writes the tables and [metrics](metrics.json), compiles the paper and checks for missing references and overflowing boxes. A paper build reads the recorded results. The larger computations are separate.

## Verify the calculations

All paths below start in this directory. Use Python with assertions enabled. The numerical scripts use the standard library unless a dependency is mentioned.

```sh
python3 -IB repro/ordinary/check_primorials.py
python3 -IB repro/ordinary/check_two_clocks.py
python3 -IB repro/ordinary/check_finite_endpoint.py
python3 -IB repro/ordinary/check_six_sevenths.py
python3 -IB repro/ordinary/check_half_rank.py
python3 -IB repro/ordinary/check_two_passes.py
python3 -B repro/ordinary/conditional/campaigns/2026-12-15_prime_long/full/cap.py --states
bash repro/shifted/check.sh
```

The first command checks the three primorial bounds of Proposition 3.1. The remaining ordinary calculations check particular finite steps. For the conditional operator calculation, [the optional instructions](repro/ordinary/conditional/README.md) give the additional computations. No numerical output proves the analytic hypotheses.

The shifted command compares each result byte for byte with its transcript. The [ten new rules](repro/shifted/new/rules.txt) follow the previous 68. Each line starts with the threshold and pure deletions, then gives groups of speeds with the same phase coefficients. The first 68 use the [earlier data](repro/shifted/shifted/) and [single-label patterns](repro/shifted/baseline/). [The finite verifier](repro/shifted/new/finite78.py) reconstructs placements without assuming the density or optimality. [The two tail counts](repro/shifted/new/uniform.py) and [the refined count](repro/shifted/new/improved.py) certify all sufficiently large integers. The million-scale density uses the million-scale result of [v4.1.0](https://github.com/silverdavi/lonely-runner/releases/tag/v4.1.0), recorded in [proof.txt](repro/shifted/shifted/proof.txt). The model limit concerns only whole-label placements.

For the dimension-five calculations use a C++17 compiler and Python. The large runs can take considerable time. The last command checks the height census through 63, including the per-height digests.

```sh
bash repro/2026-12-26_unit/geometry/check-higher.sh
bash repro/2026-12-26_unit/geometry/check.sh
JOBS=4 bash repro/2026-12-26_unit/height/check.sh
```

The other planar and missing-pair checks are below `repro/2026-12-26_{frontiers,breakthroughs,next,further}/geometry`. Each directory has its own `check.sh` with the available options. The height-four support check additionally uses Python's `z3-solver`. The candidate families with seven columns do not exhaust the unrestricted problem.

## Lean proofs

Use Lean 4.36.0 with the corresponding compiled Mathlib and dependencies. Set `MATHLIB_ROOT` to the absolute path of a Lake project with Mathlib under `.lake/packages/mathlib`. Use the standard elan installation. Run the following commands separately.

```sh
export ATLAS_LEAN="$MATHLIB_ROOT"
bash repro/2026-12-26_rounds/spectra/check.sh
python3 -B repro/2026-12-26_further/spectra/rebuild.py
bash repro/2026-12-26_next/spectra/verify_bridge.sh
bash repro/2026-12-26_unit/spectra/check.sh
bash repro/2026-12-26_push/geometry/check.sh
bash repro/2026-12-26_rounds/geometry/check.sh
```

The first two builds check the $1/4$ and $1/8$ cutoffs. The second compiles 53 original sources, a one-line import and a separately stated specification. The third checks the ordinary implication under the previous-size assumption. The fourth checks additional consequences for bounded cores. The last two concern the dimension-ten example and the two bounded classes. The full class build includes the dimension-ten example. The [Davis and OpenAI Codex source](https://github.com/1337isnot1337/solved-conjectures/blob/018a0c0abe4f9dc2893a243a117bd18b4736949a/lean/Conjectures/CosimpleZonotopeContainment.lean) is credited in the paper and the [MIT notice](repro/2026-12-26_push/geometry/LICENSE-Davis.txt) accompanies both adaptations.

The dated paths preserve imports among the supplied mathematical files. The source package does not require the research checkout. The [series DOI](https://doi.org/10.5281/zenodo.25305946) follows the latest version. The [version DOI](https://doi.org/10.5281/zenodo.25771794) identifies v5.0.0.
