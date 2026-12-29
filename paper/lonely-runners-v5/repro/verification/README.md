# Verification record for 29 December 2026

The following checks used the files distributed here. The paper distinguishes the statements checked by Lean from the mathematical consequences drawn from them.

| Calculation | Record |
|---|---|
| Fixed core, two additional speeds | [Lean output](two.txt) including all 18 axiom checks for the quarter theorem |
| Fixed core, three additional speeds | [Lean output](three.txt) for 53 original sources, a one-line import and the independent specification |
| Ordinary implication at the preceding count | [Lean output](ordinarybridge.txt) for `FixedCore.Third.Ordinary.finite_low_scores` |
| Exact dimension-ten example | [Lean output](ten.txt) for `Ten.exact_threshold` and the rigidity and attainment statements |
| Common starts | Six Python checks in [ordinary](../ordinary/) passed, including the primorial computation. Only the discrete option was run for the conditional operator calculation. |
| Shifted covers | The six [recorded outputs](../../data/raw/) for `finite78`, `uniform`, `improved`, `room`, `deep` and `million` were reproduced byte for byte. The two density evaluations share the phase data and the older baseline. |
| Higher column counts in dimension five | [Exact check](higher.txt) of the residual configurations |
| Dimension five, height through 63 | [Full replay](height.txt) of 472,658 profiles, 990,330,250 recursive states and 442,631,252 leaves. No survivors. All 63 digests matched [the per-height table](../2026-12-26_unit/height/stats.txt). |

The [class proof transcript](../2026-12-26_rounds/geometry/lean-check.txt) comes from the earlier full build. Its conclusions `Gale.least_dimension` and `Gale.optimal_factor` have different determinant bounds. The optional cross-kernel check, the full class enumeration and the further unrestricted-height subfamilies are supported by their earlier records. They were not rerun for this manuscript. A clean paper build checks file consistency and typesetting. Independent mathematical review of the arguments outside the formal proofs is still needed.
