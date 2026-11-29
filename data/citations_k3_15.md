# Verified citation table: Lonely Runner Conjecture, K = 3..15 (4..16 runners)

Convention: runners = K+1 (K nonzero speeds). Verified 2026-11-28 by fetching journal pages / arXiv abstract pages (see "Verification notes"). "Quote" = sentence from the abstract page as fetched, unless marked.

| Runners | K | Authors | Title | Venue / id (date) | Status | Computer-assisted | Statement (quote) |
|---|---|---|---|---|---|---|---|
| 4 | 3 | U. Betke, J. M. Wills | Untere Schranken fuer zwei diophantische Approximations-Funktionen | Monatsh. Math. 76 (1972) 214-217, doi 10.1007/BF01322924 | peer-reviewed | no (not checked) | Not quoted; paywalled, attribution to the 4-runner case rests on secondary sources (Rosenfeld/Chow-Rimanic/Rifford intros). |
| 4 | 3 | T. W. Cusick | View-obstruction problems | Aequationes Math. 9 (1973) 165-170, doi 10.1007/BF01832623 | peer-reviewed | no (not checked) | Bibliographic data verified (Springer/EuDML); abstract not retrieved. |
| 5 | 4 | T. W. Cusick, C. Pomerance | View-obstruction problems, III | J. Number Theory 19(2) (1984) 131-139, doi 10.1016/0022-314X(84)90097-0 | peer-reviewed | yes per Open Problem Garden ("some computer checking"); not verified at source | "the n = 4 case of a conjecture" that for n positive integers w_i some x has each ||w_i x|| >= 1/(n+1) (paraphrase of abstract; n=4 is K=4). |
| 5 | 4 | W. Bienia, L. Goddyn, P. Gvozdjak, A. Sebo, M. Tarsi | Flows, view obstructions, and the lonely runner | J. Combin. Theory Ser. B 72(1) (1998) 1-9, doi 10.1006/jctb.1997.1770 | peer-reviewed | no (not checked) | Simpler proof of K=4 per secondary sources (Chow-Rimanic); abstract not retrieved. This is also the standard source of the runner formulation. |
| 6 | 5 | T. Bohman, R. Holzman, D. Kleitman | Six lonely runners | Electron. J. Combin. 8(2) (2001) R3, doi 10.37236/1602 (pub. 2001-02-06) | peer-reviewed | yes in the usual telling, not verified | "In this paper we prove the $k=5$ case of the following conjecture" |
| 6 | 5 | J. Renault | View-obstruction: a shorter proof for 6 lonely runners | Discrete Math. 287(1-3) (2004) 93-101, doi 10.1016/j.disc.2004.06.008 | peer-reviewed | not checked | Shorter proof of K=5 (title; bibliographic data from the Toulouse repository). |
| 7 | 6 | J. Barajas, O. Serra | The lonely runner with seven runners | Electron. J. Combin. 15(1) (2008) R48, doi 10.37236/772 (pub. 2008-03-20); arXiv:0710.4495 v1 (2007-10-24) | peer-reviewed | yes in the usual telling; not verified | Abstract (paraphrase of fetched page): uses a new tool from regular chromatic number of distance graphs "to solve the first open case, seven runners". |
| 8 | 7 | M. Rosenfeld | The lonely runner conjecture holds for eight runners | arXiv:2509.14111 v1 2025-09-17, v2 2025-10-16 (no journal ref) | preprint | yes | "We prove that the lonely runner conjecture holds for eight runners." Also: "Our proof relies on a computer verification and on recent results that allow bounding the size of a minimal counterexample." |
| 9 | 8 | M. Rosenfeld | The lonely runner conjecture holds for nine runners | arXiv:2512.01912 v1 2025-12-01, v2 2026-01-27 (no journal ref) | preprint | yes (method of the 8-runner paper, improved) | "We prove that the lonely runner conjecture holds for nine runners." |
| 9, 10 | 8, 9 | T. Trakulthongchai | Nine and ten lonely runners | arXiv:2511.22427 v1 2025-11-27, v2 2026-04-18; published Electron. J. Combin. 33(2) (2026) P2.46, 2026-06-05, doi 10.37236/14972 | peer-reviewed (journal page fetched; arXiv page itself shows no journal ref) | yes | "By refining his approach with a sieve, we obtain proofs (also computer-assisted) for $9$ and $10$ runners." |
| 11, 12, 13 | 10, 11, 12 | T. Sungkawichai, T. Trakulthongchai | Eleven, twelve, and thirteen lonely runners | arXiv:2604.23906 v1 2026-04-26, v2 2026-09-01 (no journal ref) | preprint | yes | Abstract (paraphrase; page only partially quotable): "computer-assisted proof for k = 10, 11, and 12" (plus a residue-class result for k+1, p odd primes, p > k^2+k). |
| 14, 15 | 13, 14 | J. Allikvere | Fourteen and fifteen lonely runners | arXiv:2609.02604 v1 2026-09-02 (14 only), v2 2026-09-24 (adds 15) (no journal ref) | preprint | yes (exhaustive mod-prime computations; certificates on Zenodo 10.5281/zenodo.22066772, 10.5281/zenodo.22667683) | "We prove the Lonely Runner Conjecture for fourteen and fifteen runners." |
| 16 | 15 | J. Allikvere | Sixteen lonely runners: manuscript, prime certificates, geometric proof sources, and audit code | Zenodo dataset, doi 10.5281/zenodo.23304361, 2026-10-11 (v1) -- NO arXiv, NO journal | unrefereed Zenodo deposit | claimed computer-assisted (59 primes, ~5.6 CPU-years) | Zenodo description: "a computer-assisted proof of the Lonely Runner Conjecture for sixteen runners". Not independently verified; an independent re-check repo (munimtechnologies/lonely-runner-16) says no human expert has checked it. |

## Coverage by K
- K=3 (4 runners): Betke-Wills 1972, Cusick 1973 (journals).
- K=4 (5): Cusick-Pomerance 1984; simplified Bienia et al. 1998.
- K=5 (6): Bohman-Holzman-Kleitman 2001; Renault 2004.
- K=6 (7): Barajas-Serra 2008.
- K=7 (8): Rosenfeld arXiv 2025 (preprint only).
- K=8 (9): Rosenfeld arXiv 2025/26 preprint; Trakulthongchai, EJC 2026 (journal).
- K=9 (10): Trakulthongchai, EJC 2026 (journal). Only the 10-runner case with a peer-reviewed source beyond 7 runners.
- K=10,11,12 (11-13): Sungkawichai-Trakulthongchai arXiv preprint.
- K=13,14 (14,15): Allikvere arXiv preprint.
- K=15 (16): only an unrefereed Zenodo deposit by Allikvere (no arXiv found).
- Peer-reviewed through K=9 (10 runners) only; K=7 (8 runners) is peer-reviewed only via the K=8/9 EJC paper's reliance... note: the EJC paper proves 9 and 10 and builds on the 8-runner preprint; the 8-runner case itself has no journal publication found.

## Mismatches with the candidate list
1. Nine runners: candidate said Trakulthongchai only; there are two independent preprints (Rosenfeld 2512.01912 also). Trakulthongchai's paper is now in EJC 33(2) P2.46.
2. Ten runners (K=9) is published (EJC 2026), not merely arXiv.
3. Candidate "Sungkawichai-Trakulthongchai" exists, covers 11-13 runners (K=10-12). "Allikvere" exists: 14 and 15 runners (arXiv), and 16 runners (Zenodo only). So the answer to "11 through 16" is: 11-15 have arXiv preprints, 16 has only a Zenodo claim.
4. Cusick-Pomerance: the abstract's n=4 corresponds to K=4 (5 runners); consistent. Bienia et al. is a simplification, not a first proof.
5. Authorship order: Springer/EuDML disagree on Betke vs Wills first; the PDF title page reads "U. Betke und J. M. Wills".
6. Cusick year: 1973 (Aequationes Math. 9). Some sources give 1974 for a different Cusick paper ("View-obstruction problems in n-dimensional geometry", J. Combin. Theory A 16, 1974); not verified here.

## What could not be verified
- Betke-Wills 1972 and Cusick 1973: only bibliographic metadata seen; Springer full text/abstract not retrievable, so the claim that they prove exactly the 4-runner case rests on secondary sources.
- Bienia et al. 1998 and Renault 2004: bibliographic data only; abstracts not fetched. Renault's 6-runner scope is inferred from title and secondary sources.
- Whether Cusick-Pomerance, BHK, Barajas-Serra used computer assistance: not verified at source.
- Any journal acceptance for Rosenfeld 8/9, Sungkawichai-Trakulthongchai, Allikvere (none found as of 2026-11-28; searches of arxiv listings by author gave 404 so coverage relies on web search plus fetched abstract pages).
- Correctness of the 16-runner (K=15) claim: unrefereed. A William Toner 17-runner (K=16) claim is mentioned in the GitHub repo README as unrefereed and conditional on 16 runners; not opened or verified here (relevant to the paper's own K=16, K=17 claims: check priority/novelty).
- Several abstract quotes were returned by the fetch tool only as paraphrase/short excerpts; items marked "paraphrase" are not verbatim.

## BibTeX
```bibtex
@article{BetkeWills1972,
  author = {Betke, U. and Wills, J. M.},
  title = {Untere Schranken f{\"u}r zwei diophantische Approximations-Funktionen},
  journal = {Monatsh. Math.}, volume = {76}, pages = {214--217}, year = {1972},
  doi = {10.1007/BF01322924}}
@article{Cusick1973,
  author = {Cusick, T. W.},
  title = {View-obstruction problems},
  journal = {Aequationes Math.}, volume = {9}, pages = {165--170}, year = {1973},
  doi = {10.1007/BF01832623}}
@article{CusickPomerance1984,
  author = {Cusick, T. W. and Pomerance, C.},
  title = {View-obstruction problems, {III}},
  journal = {J. Number Theory}, volume = {19}, number = {2}, pages = {131--139}, year = {1984},
  doi = {10.1016/0022-314X(84)90097-0}}
@article{Bienia1998,
  author = {Bienia, W. and Goddyn, L. and Gvozdjak, P. and Seb{\H o}, A. and Tarsi, M.},
  title = {Flows, view obstructions, and the lonely runner},
  journal = {J. Combin. Theory Ser. B}, volume = {72}, number = {1}, pages = {1--9}, year = {1998},
  doi = {10.1006/jctb.1997.1770}}
@article{BohmanHolzmanKleitman2001,
  author = {Bohman, T. and Holzman, R. and Kleitman, D.},
  title = {Six lonely runners},
  journal = {Electron. J. Combin.}, volume = {8}, number = {2}, pages = {R3}, year = {2001},
  doi = {10.37236/1602}}
@article{Renault2004,
  author = {Renault, J.},
  title = {View-obstruction: a shorter proof for 6 lonely runners},
  journal = {Discrete Math.}, volume = {287}, number = {1--3}, pages = {93--101}, year = {2004},
  doi = {10.1016/j.disc.2004.06.008}}
@article{BarajasSerra2008,
  author = {Barajas, J. and Serra, O.},
  title = {The lonely runner with seven runners},
  journal = {Electron. J. Combin.}, volume = {15}, number = {1}, pages = {R48}, year = {2008},
  doi = {10.37236/772}, eprint = {0710.4495}, archivePrefix = {arXiv}}
@misc{Rosenfeld2025eight,
  author = {Rosenfeld, Matthieu},
  title = {The lonely runner conjecture holds for eight runners},
  year = {2025}, eprint = {2509.14111}, archivePrefix = {arXiv}, note = {v2, 16 Oct 2025}}
@misc{Rosenfeld2025nine,
  author = {Rosenfeld, Matthieu},
  title = {The lonely runner conjecture holds for nine runners},
  year = {2025}, eprint = {2512.01912}, archivePrefix = {arXiv}, note = {v2, 27 Jan 2026}}
@article{Trakulthongchai2026,
  author = {Trakulthongchai, Tanupat},
  title = {Nine and ten lonely runners},
  journal = {Electron. J. Combin.}, volume = {33}, number = {2}, pages = {P2.46}, year = {2026},
  doi = {10.37236/14972}, eprint = {2511.22427}, archivePrefix = {arXiv}}
@misc{SungkawichaiTrakulthongchai2026,
  author = {Sungkawichai, Touch and Trakulthongchai, Tanupat},
  title = {Eleven, twelve, and thirteen lonely runners},
  year = {2026}, eprint = {2604.23906}, archivePrefix = {arXiv}, note = {v2, 1 Sep 2026}}
@misc{Allikvere2026fourteen,
  author = {Allikvere, Jaan},
  title = {Fourteen and fifteen lonely runners},
  year = {2026}, eprint = {2609.02604}, archivePrefix = {arXiv}, note = {v2, 24 Sep 2026}}
@misc{Allikvere2026sixteen,
  author = {Allikvere, Jaan},
  title = {Sixteen lonely runners: manuscript, prime certificates, geometric proof sources, and audit code},
  year = {2026}, howpublished = {Zenodo dataset}, doi = {10.5281/zenodo.23304361},
  note = {Unrefereed; not on arXiv}}
```
