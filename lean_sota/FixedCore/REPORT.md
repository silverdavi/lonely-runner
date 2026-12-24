# Fixed-core loneliness spectra in Lean 4

24 December 2026 · Private research note

For any finite nonempty set $C$ of positive integers write $f_C(t)=\min_{c\in C}\|ct\|$, where the norm is distance to the nearest integer, and $L(C)=\max_{t\in\mathbb R}f_C(t)$. Let $S_r(C)$ consist of the values of $L$ obtained by adjoining exactly $r$ distinct positive integers outside $C$. Let $D$ take the derived set in the real line. Repeating one and the same value at arbitrarily many lists does not produce an accumulation point.

## Results

For every such $C$ and every $r\ge1$,
$$
 D^{r-1} S_r(C)=S_1(C).
$$
The next derivative is $\{L(C)\}$ and the one after that is empty. **One level earlier, equality with the two-speed spectrum fails at every depth.** With $C_*=\{2,7,8,12\}$, for all $r\ge3$,
$$
 \frac{31}{102}\in D^{r-2} S_r(C_*)\setminus S_2(C_*).
$$

| Statement | Lean theorem |
|---|---|
| Realize the rank-one envelope using one new positive integer speed | [FixedCore.G1](G1.lean#L124) |
| $D^nS_{n+1}=S_1$ for all $n\ge0$ | [FixedCore.penultimate](Main.lean#L119) |
| Final singleton and exhaustion | [FixedCore.last_level and exhausted](Last.lean) |
| $31/102$ is a limit with three additions and impossible with two | [FixedCore.Example.counterexample](Counterexample.lean#L128) |
| The exclusion persists for every $r=n+3$ at derivative $n+1$ | [FixedCore.Example.sharp](Counterexample.lean#L132) |

The December 8 proof notes supplied G1, the candidate counterexample, and the two- and three-addition cases. The all-depth result, its proof by finite separation, and the smaller exclusion certificate below were developed in this pass. All hypotheses and quantifiers appear in [Base](Base.lean) and [Derived](Derived.lean). In particular $S_r$ uses an injection on $\mathrm{Fin}\ r$ disjoint from $C$. The definition of a maximum requires both an upper bound for every real time and attainment.

## Why the dimension argument works

**Lower inclusion.** At a maximizing time, a speed is active on each side. Their sum gives a denominator at most twice the largest speed, by [Peak](Peak.lean). Adjoin increasingly large multiples of the factorial of that bound. At every old maximizer the new distance is zero, so the new maximum is strictly lower. At a displacement of half a period of the new speed it approaches the old maximum. Thus $S_r\subseteq D S_{r+1}$. Iteration gives one inclusion and propagates the counterexample to all depths. See [Main](Main.lean#L87).

**An upper bound by dimension.** Record each speed list as a vector $(1,v_1,\ldots,v_r)$. Keep only vectors in a real linear space $V$. If a point $x\in V$ has strictly better clearance than a proposed limiting value, every sufficiently low scoring line misses a fixed neighborhood of $x$ modulo one. [Finite separation](Wave.lean#L99) puts all those lines into finitely many proper hyperplanes of $V$ cut out by integer equations. The proof uses a finite net on the torus and trigonometric approximation of distance functions. Averaging a polynomial at two translates kills a nonconstant frequency along a line. Repeating this shows that a separating polynomial needs a frequency that vanishes on the line but detects $x$.

Taking derived sets commutes with finite unions and is local. Therefore a value in derivative $j$ requires $\dim V\ge j+1$, and when equality holds no point of $V$ can do better than that value. See [dimension and saturation](Derived.lean#L143). Starting with $r+1$ dimensions at derivative $r-1$, a value below the core maximum permits one proper slice. That slice must have dimension exactly $r$.

**One relation.** [Fibre](Fibre.lean) reduces the slice to $\sum a_i x_i=K t$, with primitive integer coefficients on the added coordinates. For $A=\sum |a_i|$ the best attainable minimum among these coordinates at fixed $t$ is
$$
 \psi(t)=\frac12-\frac{\|Kt-A/2\|}{A}.
$$
The proof uses signed coordinates and a Bézout identity, including the case of a nonprimitive input relation. When $A=1$ this is a single speed. When $A\ge2$, [G1](G1.lean) realizes the maximum of $\min(f_C,\psi)$ by one fresh speed. At a contact with a core speed $c$, the construction chooses $w=|nc+K|$ with $|n|\le A-1$ and $n\equiv A-1\pmod 2$. A parity-spaced set of intervals covers the full range of possible errors. If the original maximum is preserved, padding supplies a new speed. [Upper](Upper.lean) combines these arguments.

## Exact counterexample without an external search

By symmetry put $x=102t\in[0,51]$. The four core rows can clear $31/102$ only on $[235/12,173/8]$ and clear strictly throughout its interior. For the three new speeds $v,v+2,5v+55$, let $u$ be the residue of $vx$ modulo 102. Simultaneous weak clearance forces $31\le u$, $u+2x\le71$ and $5u+55x\ge1255$. Hence $x=20$ and $u=31$, impossible by parity. Along $v=51n$ at $x=20+31/v$ the values tend to $31/102$. [Point](Point.lean) and [Limit](Limit.lean) verify both bounds.

For two speeds $v<w$, subdivide by the first speed's admissible bands. In the coordinate $24vx$ a band has endpoints
$$
 a=\max(470v,2448k+744),\qquad b=\min(519v,2448k+1704).
$$
If strict improvement is impossible, each positive-length band is blocked by one interval for $w$. Weak attainment then requires exact contact at an endpoint. For $v<250$, [Finite](Finite.lean#L42) checks 249 choices of $v$ and 54 potential bands per choice, using an exact bound on $w$ and two modular tests. The kernel evaluates this certificate directly. For $v\ge250$, consecutive full bands have blocking indices increasing by exactly one. The first and last force incompatible integer inequalities for $w-v$. [Bands](Bands.lean#L79) verifies this unbounded part and [Counterexample](Counterexample.lean) connects the discrete tests to real time. No external search result enters any theorem.

## Reproduction and scope

Run `./check.sh` in this directory. The script copies the sources into a clean temporary directory, then uses Lean 4.36.0 and cached Mathlib 4.36.0. For a different location, set `MATHLIB_ROOT` to an existing Lean project with Mathlib under `.lake/packages/mathlib`. The only other imports are the accompanying modules. [Clean build output](lean-check.txt) records the axioms. The finite certificate uses `decide +kernel`.

[Bonfioli's one-speed paper](https://doi.org/10.5281/zenodo.25553521) reports two individual Lean-certified spectrum values and a large-speed formula. This note treats arbitrary fixed cores and repeated derivatives. The relevant comparisons include [Giri and Kravitz](https://arxiv.org/pdf/2304.01462v4), [Jain and Kravitz](https://arxiv.org/abs/2411.12684) and [Trakulthongchai](https://arxiv.org/abs/2611.38398). Their unrestricted and relative spectra have different quantifiers. In particular the example does not refute Giri–Kravitz Conjecture 1.5. The obstruction requires keeping the four prescribed integers. Neither research priority nor the interpretation of the formal definitions is certified by Lean.
