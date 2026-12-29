# Sources for the exposition

Checked 29 December 2026. The [main bibliography](../references.bib) and the bibliographies for [common starts](../parts/ordinary_refs.bib), [spectra and decisions](../parts/complexity_refs.bib) and [geometry](../parts/geometry_refs.bib) give publication details, versions and links. Statements about the contents of a preprint or a software release use the cited version. A source check identifies the earlier result. It does not certify its entire proof.

## Common starts and shifted covers

| Material | Source and location | Use in the paper |
|---|---|---|
| Origin of the conjecture | [Perarnau and Serra](https://arxiv.org/pdf/2409.20160), opening historical account, view obstruction and references 12, 24, 80 | Wills on homogeneous approximation, Cusick on view obstruction, Bienia, Goddyn, Gvozdjak, Sebő and Tarsi on the runner formulation. |
| Failure with shifted starts | [Blanco, Criado and Santos v4](https://arxiv.org/abs/2603.24784v4), abstract | The authors give counterexamples “starting at $n=5$”. The quantifier over starting points is essential. |
| Linear growth | [Daria Poliakova](https://arxiv.org/abs/2609.23952), abstract and `3 | “We prove $E_n\ge\lfloor n/287\rfloor$”. The construction and its use of a first qualifying speed precede the present rules. |
| Compatibility | [Chengyi Fang](https://hexagonmath.org/2611.01188v1), abstract and local replacement argument | Sixteen recipes and “$\liminf_{n\to\infty} E_n/n\ge\frac{577511}{69406489}$”. |
| Earlier covering benchmark | [S.U., 18 December note](https://github.com/SU-sakana/inazuma-474-en/blob/7c757bb59dbd74e01d5b4b208f45e304d00458b3/research-notes.md), ``1–3 and [474-runner example](https://github.com/SU-sakana/inazuma-474-en) | “The asymptotic bound is $\liminf_{n\to\infty}E_n/n\ge 498607/46541393$” and “A second 474-runner configuration attains $\gamma=1/481$.” The new table matches the latter. |
| Two rule extensions | [Bonfioli v1.3.0](https://zenodo.org/records/25694142), Remark 23 and the author's qualifications | Separate from the hardness claims and from the earlier covering audit. |
| Earlier numerical checks | [Bonfioli’s ledger](https://github.com/ElVec1o/lonely-runner-status-ledger/blob/cade06e6e9d03fa8fe0dd3d8568a68c61c0cdd8d/ledger.tsv), SHIFT-005 and SHIFT-006 | The ledger covers specified computations in v4.1.0. It does not assess the ten added rules or supply the proof of the density limit. |

## Releases

The [version DOI](https://doi.org/10.5281/zenodo.25771794) identifies v5.0.0 of the [series](https://doi.org/10.5281/zenodo.25305946). The [twenty-runner paper](https://github.com/silverdavi/lonely-runner/releases/tag/v3.0.0) counts the observer. [The map](https://github.com/silverdavi/lonely-runner/releases/tag/v4.0.0) supplies the one-addition identity, the $31/102$ example, the earlier decision reduction and the dimension-twelve example. [The shifted paper](https://github.com/silverdavi/lonely-runner/releases/tag/v4.1.0) supplies the 68-rule comparison. [The December 27 paper](https://github.com/silverdavi/lonely-runner/releases/tag/v4.2.0) supplies the previous dimension-five result and reduction lemmas.




## Ordinary runners

Checked 29 December 2026. The two-clock formula and the Gaussian alternative have proofs in the text. Proposition 3.1 covers a finite range. Its extension to all larger sizes requires additional estimates. Neither the proposed universal constant nor the necessary conditions on twenty speeds imply a new unrestricted count.

### Attribution

* Jaan Olev, [thermal preprint, Theorem 2.2(a) and Problem 3](https://zenodo.org/records/25722228). The PDF states the first-order formula and asks for the “minimum possible value of K(V)” among tight configurations. The manuscript treats only the possibility of infimum zero at a fixed count. It supplies no example with infimum zero. The coefficient of the two-clock perturbation uses units of time, while Olev perturbs the individual phases.
* [Olev, Theorem 1.2](https://zenodo.org/records/25719434) concerns rational rank at unrestricted support for a weak cover. I checked the title, author and theorem locators against the Zenodo metadata, deposited source and PDFs. The earlier odd-row results are [Beck and Everett, v3](https://arxiv.org/abs/2609.06259v3) and [Yi, Gill, Kim and Bu, v3](https://arxiv.org/abs/2610.40694v3). The latter's abstract gives the ternary bound “for $n\ge 9$”. The Beck and Everett arXiv byline names Samuel Everett.
* Alejandro Alvarez, [Tight Lonely Runner sets near the consecutive speeds, version 2](https://github.com/Gusanidas/lonely-runner-classification/tree/b77cb0f06523976f3d42c71545c3163dce3c2b1d). The [public README, classification paragraph](https://raw.githubusercontent.com/Gusanidas/lonely-runner-classification/b77cb0f06523976f3d42c71545c3163dce3c2b1d/README.md) gives “$29r\le N$” and the exact partner criterion. At step one this covers eleven replacements already for $N\ge319$. [Wang's proof](https://github.com/fireicecup/lonely-runner-replacements/blob/6d5b5392f916b3b66b2358aa7e5a9c237c4e1f19/PROOF.md) treats ten without a count cutoff. The distinction in the scaled estimate is the possibility of insertions outside the step lattice. [Goddyn and Wong, Integers 6, A38](https://doi.org/10.5281/zenodo.8275490) is the original acceleration source.
* The abstract of [Dumitru and Nacu](https://arxiv.org/abs/2612.35780) allows “all but $o(k)$ speeds” below or at $2k+2$ for stability and gives both progressions. [Peng v2](https://arxiv.org/abs/2612.20846v2) treats weak covers with every speed bounded by $(2+\epsilon)k$. The six-sevenths estimate prescribes initial density, retains exceptional heights and changes the ceiling.
* [Ren, Research Note II, lines 34–59](https://github.com/Jiaxuanren030125/lonely-runner-quantitative-bounds/blob/0e34d99328ac8817110d9908bbf4719c2a334401/supplements/height/height.tex#L34-L59) gives the pair exponent $54/25$, with an unspecified positive proportion, for sets of at most $N$ speeds. The note identifies the two external dependencies at that exponent. The conditional fraction in the manuscript has a larger exponent and an energy hypothesis.
* [Hu and Jing](https://arxiv.org/abs/2610.23790) state the absolute gain above $1/(2k)$. [Dubats, gain55](https://doi.org/10.5281/zenodo.25406094) records “211/(400n)” and the measure bound in the archive description. The earlier clearance inequality and doubling-chain result come from [v4.0.0](https://github.com/silverdavi/lonely-runner/releases/tag/v4.0.0) and [v4.2.0](https://github.com/silverdavi/lonely-runner/releases/tag/v4.2.0). The twenty-speed height calculations take the nineteen-speed result in [v3.0.0](https://github.com/silverdavi/lonely-runner/releases/tag/v3.0.0) as input.

* [Peng v2](https://arxiv.org/abs/2612.20846v2), abstract, describes the range up to $(2+\epsilon)n$ and says “every counterexample or tight instance is obtained from $[n]$ by doubling some of its elements.”
* [Yi, Gill, Kim and Bu](https://arxiv.org/abs/2610.40694v3), abstract, “We classify primitive sets of four to seven speeds with $\mathrm{ML}<1/n$.” This concerns the fixed count, alongside the short relations used in Section 3.
* [Beck and Everett](https://arxiv.org/abs/2609.06259v3), title and authors, *Lonely Runner Relations*. The bibliography uses the revised author list.

## Decisions and spectra

### Sources checked on 29 December 2026

* [Silver, v4.0.0](https://github.com/silverdavi/lonely-runner/releases/tag/v4.0.0), Theorems 5.1, 5.2 and 8.1. The [tagged proof of Theorem 8.1](https://github.com/silverdavi/lonely-runner/blob/v4.0.0/repro/exact_threshold_complexity/REPORT.md) supplies the shifted cover in §2, the neutral rows in §3 and the finite forbidden-tuple game in §5. Support sizes are two through ten. The parity identity and the tiling are further arguments.
* [Poliakova, §3](https://arxiv.org/pdf/2609.23952) uses maximum affected speed 192 and primes 2, 3. The ordered prefix proof only uses the older one-row saving per scale.
* [Bonfioli, v1.2.1, results NP-7 and PI-8](https://github.com/ElVec1o/lonely-runner-np-complete/blob/v1.2.1/RESULTS.md), [covering radius, v1.0.0](https://doi.org/10.5281/zenodo.25553524) and [prescribed shifts at the conjectured threshold, v1.3.0](https://doi.org/10.5281/zenodo.25694142). The radius record gives weak gap hardness. The prescribed-phase theorem concerns an existential choice of time. Neither supplies a distinct-speed all-starts many-one reduction at the count-dependent threshold.
* [Giri and Kravitz, v4, Conjecture 1.5](https://arxiv.org/pdf/2304.01462v4) varies all speeds. [Jain and Kravitz](https://arxiv.org/abs/2411.12684) and [Trakulthongchai](https://arxiv.org/abs/2611.38398) describe relative spectra in the abstracts. [Bonfioli, v1.0.2](https://doi.org/10.5281/zenodo.25723084), abstract, gives the exact one-speed formula for $x\ge2(\max V)^2$. This is the corrected version under concept DOI 10.5281/zenodo.25553521.
* [Cslovjecsek, Malikiosis, Naszódi and Schymura](https://arxiv.org/pdf/2009.12080#page=17), Conjecture 4.3 and Theorem 4.8, prove shifted clearance for three distinct absolute rates. The quarter-cutoff Lean development includes a separate proof.
* [Hough](https://arxiv.org/pdf/1307.0874), introduction on the Lovász local lemma and successive prime scales, gives background on covering systems. [Moser and Tardos](https://arxiv.org/pdf/0903.0544), Lemma 2.1, proves the witness-tree product bound. [Haeupler, Saha and Srinivasan](https://arxiv.org/pdf/1001.1231), Theorem 2.2, extends the tree argument to another event. The restriction to nonempty offspring in the proof controls newly created hits.

### Verification boundary

The general low interval and the optimal two- and three-addition cutoffs have Lean 4 proofs. The displayed large-core constructions are proof outlines, with the interval, rate and divisibility checks in those proofs. The uniform linear bound for fixed core size and the counting assertion are mathematical consequences given in the text. The complexity reductions and the short-period estimate are mathematical proofs. Polynomial many-one hardness with independent starts and distinct speeds remains open in this work.

## Geometry references and scope

The numbering of the Blanco, Criado and Santos results follows [arXiv version 4](https://arxiv.org/abs/2603.24784v4), the version used for the question. The journal DOI is [10.1007/s13163-026-00609-0](https://doi.org/10.1007/s13163-026-00609-0).

| Key | Source and check |
| --- | --- |
| geoHM | Henze and Malikiosis, [Theorem 1.1, Section 3](https://arxiv.org/pdf/1609.01939), connect the torus and projected bodies. Their description on p. 4 reads “we pass to lattice zonotopes through orthogonal projections”. The manuscript proves its own closed-set translation formula. |
| geoMSS | Malikiosis, Santos and Schymura, [Definition 1.2, p. 3](https://arxiv.org/pdf/2411.06903v2#page=3), define the Lonely Vector Property via “a vector that is not parallel to any other vector”. Section 4 explains the deletion criterion. |
| bcs | [Question 1.17, p. 8](https://arxiv.org/pdf/2603.24784v4#page=8) asks “Does every cosimple zonotope contain an sLR zonotope of the same dimension?” [Theorem 4.5, p. 23](https://arxiv.org/pdf/2603.24784v4#page=23) characterizes the allowed deletions and diagonals. [Corollary 4.11, p. 26](https://arxiv.org/pdf/2603.24784v4#page=26) gives “a set S of 12 lattice vectors” and points to Figure 3, left. That picture symmetrizes the representatives in a triangular grid. The new plot gives one sign per pair and the residue classes for the extra segment. |
| geoDavis | Cinna Davis, [opening theorem](https://itsdavis.com/solved-conjectures/results/cosimple-zonotope-containment/proof/), “a cosimple lattice zonotope of dimension 36 with 38 generators”. The theorem covers arbitrary translations. |
| geoDavisLean | [Formal source at 018a0c0](https://github.com/1337isnot1337/solved-conjectures/blob/018a0c0abe4f9dc2893a243a117bd18b4736949a/lean/Conjectures/CosimpleZonotopeContainment.lean), opening comment, “a negative answer to Question 1.17”. SharpTen.lean records the adaptation from Davis and OpenAI Codex via the dimension-twelve work. Retain LICENSE-Davis.txt with redistributed source. |
| silverfour | [v4.0.0](https://github.com/silverdavi/lonely-runner/releases/tag/v4.0.0), Section 9, “Rigid 12-Dimensional Cosimple Lattice Zonotope”. |
| silverchains | [v4.2.0](https://github.com/silverdavi/lonely-runner/releases/tag/v4.2.0), Part II, “unit dilation 1 suffices whenever S ≤ 511”. The prior work also supplies the two-singleton lemma, the general volume estimate, and the seven-row slope solver. The new dimension-five statement extends the unit range. |
| geoMahler | The original planar polygon result appears in [The Mathematical Works of Kurt Mahler, item M59](https://ems.press/content/book-chapter-files/27390#page=5), “Ein Minimalproblem für konvexe Polygone”, Mathematica (Zutphen) 7 (1938), 118–127. In the centrally symmetric case the product is at least eight. An elementary derivation follows below. |

For the area inequality choose points of the body maximizing the absolute determinant and transform them to the coordinate vectors. The body lies between the diamond and square, as does its polar. In the first quadrant take a diagonal boundary point $(t,t)$ and a supporting polar point $(u,v)$. Then $u+v=1/t$ and each coordinate belongs to $[0,1]$. The quadrant areas are at least $t$ and $(u+v)/2$, by taking hulls with the origin and the unit vectors. Their product is at least $1/2$. Cauchy–Schwarz across the four quadrants gives the bound eight.

### Verification boundaries

* The ten-dimensional example is an integral quotient. The absolute determinant of columns 1 and 4 through 12 of Ten.U is one, so the width calculation is in the correct lattice. The Lean results Ten.exact_threshold and Ten.rigidity apply to arbitrary translations.
* Gale.least_dimension and Gale.optimal_factor make different assumptions. The former uses at most eleven rows in the exclusion and determinant bound 19. The latter uses at most twelve rows and bound 12. Both concern excess two.
* The extension to 59, the height and missing-pair results and the seven-column computations use separate mathematical and computer-assisted proofs. The height-four dilation check uses Z3. The dimension-five planar runs use exact integral cone checks, with C++ and Python in the trusted base. The height totals are taken from the last line of data/raw/stats.txt.
* No calculation rules out a counterexample at unit scale for unrestricted seven-column diagrams. Having no singleton is only a necessary condition for failure.
