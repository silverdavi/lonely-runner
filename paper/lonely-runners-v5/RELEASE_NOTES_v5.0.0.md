# Lonely runners at equality and with shifted starts

v5.0.0 · David H. Silver · [Paper](main.pdf) · [Source and verification](README.md) · [Version DOI](https://doi.org/10.5281/zenodo.25771794) · [Series archive](https://doi.org/10.5281/zenodo.25305946)

The runners of speeds one and two leave the observer a third of a lap twice per period, for a total time of zero. Give the faster runner a head start of a tenth of a lap and the observer gains a twentieth of a period of clear time. How much of a race can one recover from those instants?

## What changed

* **Common starts.** A partition into two clocks counts isolated contacts. Olev’s question about Gaussian errors leads to a finite test for whether the first-order coefficient can approach zero. For progressions of arbitrary step, Proposition 3.1 allows replacements outside the progression lattice. At step one, [Alvarez](https://github.com/Gusanidas/lonely-runner-classification/tree/b77cb0f06523976f3d42c71545c3163dce3c2b1d) gives a stronger classification.
* **Keeping a core fixed.** The sharp uniform cutoffs for two and three free speeds are $1/4$ and $1/8$, including the endpoints. The proofs and their consequences for ordinary runners are included.
* **Moving the starting points.** Ten more rules give $\liminf E(n)/n>1/87.93572$. The estimate $E(n)\ge\lfloor n/88\rfloor$ now starts at 1,646,316, down from 1,787,820 in [v4.1.0](https://github.com/silverdavi/lonely-runner/releases/tag/v4.1.0).
* **Deciding the universal test.** Distinct speeds give a polynomial parity reduction at $1/(k+1)$. A polynomial many-one reduction works when repeated speeds have independent phases. A many-one reduction for distinct speeds remains open.
* **Fitting one zonotope inside another.** In dimension ten the diagram of [Blanco, Criado and Santos](https://arxiv.org/abs/2603.24784v4) has exact threshold $4/3$ for arbitrary translated containment. Two bounded classification results specify where the dimension and the factor are sharp. In dimension five, unit containment now holds through normalized volume 2,047, up from 511 in [v4.2.0](https://github.com/silverdavi/lonely-runner/releases/tag/v4.2.0).

Section 3 includes proposals and conditional arguments alongside the finite proposition. The general lonely runner conjecture, the proposed $0.565/k$ estimate and unrestricted unit containment in dimension five remain open. Lean proofs, exact programs and the mathematical arguments they require are identified separately in the source package.

The [verification record](repro/verification/README.md) identifies the calculations rerun for this version. The [source notes](analysis/reference_audit.md) give the earlier results and their scope.
