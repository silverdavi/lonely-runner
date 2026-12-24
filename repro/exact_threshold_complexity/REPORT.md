# Complexity at the exact shifted lonely runner threshold

24 December 2026. Private proof draft. The proofs below are new derivations in this investigation, with small independent computational checks. They have not had an external proof audit or a formal verification.

## Decision problems and conclusions

Write \(N=k+1\) for \(k\) distinct positive binary integer speeds \(V\) and the observer. Write \(F(V,s)=\max_{t\in\mathbb T}\min_i\|v_i t+s_i\|\).

| Input and question | Result | Reduction |
|---|---|---|
| Prescribed rational phases. Is \(F(V,s)\ge 1/N\)? | NP-complete, even with at most \(k^\epsilon\) nonzero phases on one common phase grid of denominator \(64N^2\) with gap \(1/(32N^2)\) on each side | Deterministic many-one |
| Prescribed rational phases. Is \(F(V,s)>1/N\)? | Same. Both reductions give strict inequalities on the yes and no sides | Deterministic many-one |
| Some phases prescribed, remaining phases universally quantified. Either comparison at \(1/N\) | \(\Pi_2^P\)-complete with the same gap, even for at most \(k^\epsilon\) phases other than prescribed zeros for any fixed \(\epsilon>0\) | Deterministic many-one |
| Just the speeds. Is \(\forall s\in\mathbb T^k,\ F(V,s)\ge 1/N\)? | \(\Pi_2^P\)-complete under polynomial truth-table reductions | Nonadaptive polynomially many queries. Equivalently one main query after finding a critical prefix using \(O(\log N)\) small queries |
| The same all-phase question with \(>1/N\) | Same | Same |
| All phases with arbitrary input rational threshold | In \(\Pi_2^P\), and in coNP for polynomially bounded speeds | Small rational phase certificates. With Bonfioli's cited hardness result the binary version is many-one complete |

For the normalized shifted lonely-runner zonotope, the fourth row is exactly the covering-radius test \(\mu(Z_V)\le(k-1)/(k+1)\), by [Malikiosis–Santos–Schymura, Proposition 1.8](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/linearly-exponential-checking-is-enough-for-the-lonely-runner-conjecture-and-some-of-its-variants/A51A991DE89B8C9C2E2FF13FBD4501DA). A common speed gcd can always be divided out.

The hard speed magnitudes are exponential. The truth-table reduction at the exact all-phase threshold leaves open **uniform many-one hardness** there. Strong \(\Pi_2^P\)-hardness with polynomially bounded speed magnitudes under many-one reductions would imply \(\Pi_2^P=\mathrm{coNP}\) and collapse the polynomial hierarchy. For common zero starts, even a single no-instance at the non-strict threshold would refute the ordinary LRC. A valid-instance many-one reduction from SAT would produce one on every unsatisfiable formula. Nothing below establishes such a result.

### Public comparison

[Bonfioli's December 23 archive](https://doi.org/10.5281/zenodo.25549988), [results index NP-7, PN-2, WI-1, PI-8](https://github.com/ElVec1o/lonely-runner-np-complete/blob/v1.2.1/RESULTS.md) and [later index](https://github.com/ElVec1o/lonely-runner-np-complete/blob/v1.4.0/RESULTS.md) treat fixed thresholds for specified phases, near-LRC thresholds above the bound for ordinary speeds, and a variable-threshold gap for all phases. The use of congruence exclusions to encode Boolean choices is already present there. [Bonfioli's covering-radius paper](https://doi.org/10.5281/zenodo.25553524), [source and open questions](https://github.com/ElVec1o/lonely-runner-zonotope-hardness/blob/v1.0.0/paper/paper.tex), gives weak many-one gap hardness at variable thresholds and sketches membership. The distinction here is the exact count-dependent threshold, and the universal-phase argument uses a different finite game. Priority outside these sources remains to be checked.

## 1. Upper bounds

Assume \(0<\delta<1/2\), which covers \(k\ge2\). The outside and endpoint cases follow directly or by the same cell argument with redundant cuts removed. For fixed phases in the closed unit cube the cuts in \(t\in[0,1]\) are
\[
0,\quad1,\quad (j\pm\delta-s_i)/v_i \qquad(-1\le j\le v_i+2).
\]
They include every possible boundary of every distance test. For a specified rational phase vector, an endpoint or a midpoint between consecutive cuts witnesses either type of success with polynomial bit length. Direct checking needs no list of all cuts. With bounded speeds one may enumerate and sort them all.

For universal phases partition the closed phase cube by signs of all pairwise differences among these affine forms, retaining ties and including the cube faces. Each nonempty cell has constant success status, including for strict tests. Indeed the cuts, boundary coincidences and the signs of all interval tests at every endpoint and open interval are determined by their weak ordering. No choice of a unique maximizing time is needed.

Even though there may be exponentially many cuts, each difference has polynomial bit length after clearing denominators. A nonempty cell has a polynomial-bit rational point. Preserve equalities, replace strict inequalities \(L>0\) with \(L\ge u\), add \(0\le u\le1\), and maximize \(u\) on the resulting compact polytope. A positive optimum exists by cell nonemptiness and finiteness. At an optimal vertex, Cramer's rule uses only \(k+1\) constraints, giving polynomial bit length regardless of the number of cuts. Hence any failure has a polynomial-bit phase witness. Quantifying universally over the bounded rational phase encodings, then existentially over a time witness, proves membership. For polynomial speeds the inner decision is deterministic polynomial time, giving coNP.

## 2. An elementary family of shifted covers

We use the local substitution of [Poliakova, §3](https://arxiv.org/abs/2609.23952), with a direct verification to record the precise phase convention. For each large \(N\), start with \(2,4,\ldots,2N\) at zero and choose any \(r\) positive scales \(\gcd(c,6)=1\) with \(96c\le N\). At each scale, all speeds in this table are multiplied by \(c\).

| Operation | Base speeds | New phase |
|---|---|---|
| Remove | 8, 32, 192 | |
| Shift | 12, 24, 48, 96 | \((N+1)/(2N)\) |
| Shift | 16, 64 | \(-1/N\) |
| Add | 3, 9 | \(1/4\) |

All changed base speeds have only prime factors 2 and 3, so the scales are disjoint by uniqueness of the factor coprime to 6. The added speeds are odd. We get \(m=N-r\) rows of height at most \(2N\) with a prescribed rational phase vector giving \(F<1/N\).

Indeed among the original rows take the least \(q\) with \(\|qt\|\le1/(N+1)\) by pigeonholing the \(N+1\) points \(0,2t,\ldots,2Nt\). An unchanged row suffices. Otherwise \(qt=a+z/N\) with \(|z|<1\) and \(a\) odd, since \(q/2\) is an original row. For \(q/c=8,16,32,64\), the new row \(3q/2\) has phase-adjusted value \((3z+1)/(2N)\) modulo 1, which works for \(z<1/3\). For \(z\ge1/3\) use the rephased row \(bq\) with \(b=2\) for base 8 or 32, otherwise \(b=1\). The adjusted value is \((bz-1)/N\). For base 24, 48, 96, 192 use row \(q/2\) at \((z+1)/(2N)\). For base 12 choose \(b=1\) or 3 with \(ba\equiv-1\bmod4\). The added speed \(bq/4\) gives distance \(|bz|/(4N)\). Every bound is strict, and the circle is compact. In particular \(N\ge576r\) leaves room for \(r\) substitutions by taking the first \(r\) numbers congruent to 1 modulo 6.

## 3. A row at the point of failure

Let \(\delta=1/N\). For either comparison \(\triangleright\in\{\ge,>\}\), choose a prefix \(P\) and its next speed \(b\) in the ordered cover above. Use two properties.

1. At the phases under consideration \(P\) admits an \(x\) with all distances \(\triangleright\delta\).
2. At some phases of \(P,b\), every such \(x\) for \(P\) satisfies \(\|bx+s_b\|\le\delta\).

For prescribed phases we put speed 2 last. As shown in §4 the prefix obtained by deleting it works and has an explicit witness. For all-phase decisions take the last prefix that clears for every choice of phases, for the chosen comparison. Then (1) holds for every phase vector of \(P\), and failure at the next prefix implies (2), with strict \(<\delta\) when testing \(\ge\).

### Dilating the prefix and replacing the next speed

Let \(L\) be a product of distinct odd primes coprime to \(b\). Dilate \(P\) by \(L\). A congruence exclusion uses a squarefree \(Q>1\) dividing \(L\), with \(2Q<N\), and a different reduced fraction \(h/Q\) for each exclusion, where \(1\le h<Q\). Its new speed is
\[
w=bLh/Q.
\]
The speeds are integers and distinct, and none belongs to \(LP\) since \(b\) is coprime to \(Q\). At time \(t=(m+x)/L\), \(m\in\{0,\ldots,L-1\}\), the prefix sees time \(x\). For arbitrary phase on the new speed, a fixed \(x\) rules out at most one residue of \(bm\bmod Q\), as the phase values are \(1/Q\)-spaced and \(2\delta<1/Q\). This holds for both open and closed bad intervals.

Conversely take phases witnessing (2). For each eligible \(x\), choose an integer \(n(x)\) with \(bx+s_b=n(x)+e\), \(|e|\le\delta\). To forbid residue \(a\bmod Q\) set the new phase to \(h(s_b-a)/Q\). The measured phase is then
\[
\frac hQ\bigl(bm+n(x)-a+e\bigr)\pmod1.
\]
A matching residue of \(bm+n(x)\) yields distance at most \(h\delta/Q<\delta\). Every nonmatch yields distance at least \(1/Q-h\delta/Q>\delta\). The **same** \(n(x)\) works across all exclusions. At fixed \(x\), \(bm+n(x)\) takes all residues modulo \(L\).

Every construction with fewer than \(N-1\) rows can be padded to that count without changing its answer at the chosen threshold. Choose a prime \(q\in(N/4,N/2)\), for instance by Bertrand's postulate with \(\lfloor N/4\rfloor\) and \(4\mid N\). Dilate all existing speeds by \(q^5\). At levels \(i=1,\ldots,5\), use as many of \(h q^{5-i}\), \(1\le h<q\), as needed. These speeds are distinct below \(q^5\). For any original good time \(u\), choose \(t=(m+u)/q^5\) digit by digit, from the lowest base-\(q\) digit of \(m\) upward. At level \(i\) each new row forbids at most one digit, and the earlier constraints are unchanged. Thus all new rows can simultaneously clear strictly for every phase assignment. Conversely any final good time projects to an original one. Capacity \(5(q-1)\) suffices for large \(N\).

## 4. NP-completeness with prescribed phases

Start with the [NP-complete restriction of 3-CNF](https://arxiv.org/abs/1912.08032) in which every clause has three distinct variables. Give each variable an odd prime and restrict its residue to 0 and 1 by forbidding all others modulo that prime. For each clause forbid its single false tuple modulo the product of the primes in its support. Remove duplicate constraints. In general choose primes above the formula size to accommodate clause multiplicities. The Chinese remainder theorem gives equivalence to satisfiability.

Put \(b=2\), a row unaffected by §2, and let \(P\) contain all other rows of that construction. Use their original prescribed phases. The explicit time
\[
 x=\frac{3}{8N}
\]
gives every row in \(P\) distance at least \(3/(2N)\). Indeed unchanged even rows are between \(3/(2N)\) and \(3/4\) modulo one. At the rows shifted by \(-1/N\) the value is between \(5/N\) and \(1/4\). At the half-shifted rows it is between \(1/2\) and \(7/8+1/(2N)\), and the added odd rows are between \(1/4\) and \(1/4+27/768\). These bounds hold for every scale \(c\le N/96\).

Take \(\eta=1/(16N^2)\). The full cover has \(F\le\delta-\eta\). Indeed its maximum is positive and strictly below \(\delta\) by §2. It has two active rows with opposite slopes, since otherwise moving in one direction improves every active row. As phases are on the \(1/(4N)\)-grid, solving the two active equations shows the height has denominator dividing \(4N(i+j)\) for some speeds \(i,j\le 2N\). The benchmark \(1/N\) lies on the same grid of denominator \(4N(i+j)\). This proves the gap. At any \(x\) with prefix distances greater than \(\delta-\eta\), the pivot speed 2 thus has distance at most \(\delta-\eta\).

Use the exclusion phases of §3, and phase zero on all padding rows. For a satisfiable formula choose the explicit \(x=3/(8N)\) and a lift encoding a satisfying assignment. Nonmatches have distance at least \(1/Q-\delta\ge\delta+1/N^2\) since \(2Q<N\). The padding lifts can clear \(1/(2q)\) weakly, by excluding only one digit per row for open bad arcs of length \(1/q\), and \(1/(2q)\ge\delta+1/N^2\). The resulting value is at least \(\delta+\eta\). For an unsatisfiable formula every \(x\) either fails the prefix at level \(\delta-\eta\) or has a matching exclusion on every lift, giving distance at most \(\delta-\eta\). The result is at most \(\delta-\eta\). Finally round all phases to the nearest multiple of \(1/(64N^2)\). The maximum changes by at most the largest rounding error, leaving a gap of at least \(\eta/2\) on both sides.

## 5. A finite game for universal phases

Variables have finite nonempty domains, written in unary. Each row is a nonempty subset of variables. Repetitions of rows are allowed. The adversary chooses one forbidden tuple on each row. The question is whether **for every such choice there exists a joint assignment avoiding all forbidden tuples**. We prove this is \(\Pi_2^P\)-complete with support sizes between two and ten. Membership follows from the two quantifiers. The proof below reduces the [standard complete problem](https://arxiv.org/abs/1908.05361) \(\forall U\exists X\) 3-CNF to this game. The support-only description is important because each starting phase is independently adversarial.

### Making four copies

Take two existential selector bits \(a,b\). For each selector value \(\sigma\in\{0,1\}^2\), make a separate copy of every variable and clause of \(F(U,X)\). For each universal variable in each copy add a unit choosing its value, with sign left free. Guard every clause including the units by disjoining the literals \(a\ne\sigma_1,\ b\ne\sigma_2\). These are the \(m\) main clauses, each of width at most five. Each occurrence has its intended literal and is called ordinary, except for the one free literal of every guarded unit. Both selector literals in a guarded unit are ordinary.

If the quantified formula is true, each choice of free signs permits each of the four copies to be selected. If false, the adversary can use a bad universal assignment in all four copies.

### Testing orientations

Call selectors and all copy variables roots. Make their number even by adding an unused root if needed. Take \(d\ge2\) large enough that, at each root, ordinary positive occurrences fit in \(d+1\) places and ordinary negative ones fit in \(d\) places. Add dummy occurrences to fill all places. Give each positive place weight \(d\) and each negative place weight \(d+1\). For every free occurrence add one dummy partner and give both weight \(H=2d(d+1)\). Dummies are absent from all main clauses.

For each occurrence \(j\), real or dummy, introduce a private bit \(p_j\). Put one link row on \((x_j,p_j)\), where \(x_j\) is its root. For arbitrary forbidden tuples this is a Boolean clause \(\ell_j(x_j)\lor \ell'_j(p_j)\) with independent signs. We will force the ordinary root signs to agree with the intended pattern up to root complementations if the adversary manages to block every assignment.

Use an address consisting of five further variables
\[
 z\in[Z],\quad h\in[2],\quad y\in[d+1],\quad w\in[d],\quad u\in[A],
 \qquad A=2m+1.
\]
If \(R\) is the even number of roots and \(B\) the number of free occurrences, set \(Z=R/2+B+1\). Write \(P=ZHA\) for the number of addresses and \(S=(Z-1)HA\). Include the following rows.

* One test per positive place on \((p_j,z,h,y)\), per negative place on \((p_j,z,h,w)\), and per heavy place on \((p_j,z)\). A test forces one value of \(p_j\) at addresses matching the address part of its forbidden tuple. The number of addresses it touches is \(A\) times the weight of the place.
* For each main clause, one row on the full address and the private bits of its real occurrences. This constrains only one address chosen by the adversary. There it excludes one Boolean pattern.
* \(HA-1\) copies of the full address as filler rows, each excluding a single address.

The total number of test incidences over all addresses is \(2S\). Each root contributes \(2Ad(d+1)=HA\) ordinary incidences and each heavy pair contributes \(2HA\). Everything has polynomial size.

### A false quantified formula lets the adversary win

Choose the intended ordinary signs and the bad free signs for the main clauses, with opposite heavy partners. Write each link as \(\ell_j(x_j)\lor\neg p_j\). Assign each root a distinct pair \((z,h)\) using the first \(R/2\) values of \(z\). Index its positive places by \(y\), its negative places by \(w\), and use the tests to force \(p_j=1\) at the assigned locations. Every such address now forces opposite literals on the same root. Assign each heavy pair its own remaining \(z\) before the final value, and force both bits to 1 there as well. The fillers delete all but one address over the final \(z\). At that address put all main clauses, each forbidding the all-zero tuple of its private bits. This requires a true original literal per guarded clause, which is impossible.

### An adversary win forces a false quantified formula

Suppose a choice of forbidden tuples leaves no joint solution. At least \(S+1\) addresses survive the fillers. At least \(S+1-m\) of these have no active main clause. At each such address links and tests alone must contradict one another. Each tested private bit is forced at most once. Its link either becomes vacuous or forces one literal on one root. Untested private bits can always satisfy their link. Therefore a contradiction requires a pair of tests forcing opposite root literals at the same root. Select one such pair per address.

This consumes all but at most \(2(m-1)\) of the \(2S\) test incidences. For each root the signed sum over **all** its test incidences, using the root sign in each link, has absolute value at most \(2(m-1)\) because selected pairs cancel. That sum is a multiple of \(A\), hence zero. At any universal root the two heavy places must have opposite link signs since their combined weight if aligned exceeds all ordinary weight. The ordinary places with positive link sign must therefore have weight \(d(d+1)\) at each root. If they comprise \(i\) positive places and \(j\) negative places, then
\[
 id+j(d+1)=d(d+1),\qquad 0\le i\le d+1,\quad 0\le j\le d.
\]
Coprimality forces \((i,j)=(d+1,0)\) or \((0,d)\). Complementing each root as necessary gives exactly the intended ordinary signs. The real heavy signs now specify some universal choices.

Assume for contradiction the quantified formula is true. Some surviving address has at most one test since \(2S\) incidences cannot give two at each of \(S+1\) surviving addresses. At an untested occurrence, if its root literal is true we may choose its private bit freely, in particular to satisfy its main clause no matter which tuple is forbidden. If false, we choose the bit to satisfy its link. No private bit belongs to two main clauses.

If a test is active at occurrence \(j\), satisfy its root literal so its forced private bit is harmless. We can choose a satisfying branch in such a way that every main clause still has a true **untested** literal.

* If the root is a copy variable, choose a different copy, set the tested root as required in the inactive copy and satisfy the selected copy. All inactive clauses have a true untested guard.
* If the root is a selector, give it the required value. If its tested occurrence is real, set the other selector differently from the label of the copy containing that occurrence. The tested clause then has its other guard true and the selected copy has no tested occurrence. A dummy occurrence needs no such condition.
* An unused root or the absence of any test leaves the branch unrestricted.

Satisfy the selected copy using truth of the quantified formula for the given free signs. At this address all active main clauses can now be met using the untested true literals. This contradiction proves the game equivalence.

## 6. From the game to the all-phase threshold

For each game variable of domain size \(d_i\), choose a different prime \(p_i>d_i\) coprime to \(b\), also larger than the initial number of rows in the game. Enlarge each domain to \(\mathbb Z/p_i\), adding \(p_i-d_i\) unary rows on that variable. If the original game is true, at least \(d_i\) colors at each variable survive every choice of unary exclusions. Take any \(d_i\) of them and relabel. Any forbidden tuple outside those subdomains is vacuous and can be replaced by an arbitrary forbidden tuple inside for the purpose of finding a solution. Conversely a winning adversary on the original domains can delete exactly their complements and use the same forbidden tuples.

Use \(L=\prod p_i\). A row on support \(I\) uses \(Q=\prod_{i\in I}p_i\), so its forbidden tuple is a single residue modulo \(Q\) by the Chinese remainder theorem. There are enough distinct units \(h\bmod Q\) to assign different reduced fractions on repeated supports. This follows from the prime size for original rows and from \(p_i-d_i\le p_i-1\) for unary rows, since the original game has no singleton supports.

At a critical prefix of §3, dilate and replace \(b\) by all these rows, with no prescribed phases. If the game is true, choose a good \(x\) for the prefix at the supplied phases. Each additional row forbids at most one residue of \(bm\) modulo its \(Q\). The game supplies a simultaneous avoiding assignment, hence an integer \(m\) by CRT and invertibility of \(b\). This clears every row. If the game is false, take a winning set of exclusions, choose the failing prefix-plus-\(b\) phases and set the new phases by §3. At every eligible \(x\) and every \(m\), the residues of \(bm+n(x)\) trigger at least one exclusion, hence a distance strictly below \(\delta\). The padded answer is identical to the game answer.

### Polynomial sizes and critical-prefix selection

Here is one deliberately loose uniform parameter choice for both reductions. Let \(D\ge10\) bound the number of initial variables, their domain sizes and the initial number of row or clause supports with repetitions. Choose an integer \(T>D\) by doubling until there are at least \(D+\lceil\log_2(2N)\rceil+1\) primes in \((D,T]\), where
\[
 r=D(T+1)+2,\qquad N=4(T^{10}+576r+10).
\]
This is polynomial by the prime number theorem and a sieve suffices. There are at most \(\log_2(2N)\) prime divisors of any possible \(b\), so the primes can be chosen after the prefix. All \(Q\le T^{10}<N/2\), and there are at most \(D+DT<r\) exclusions including unary rows. Generate the cover of §2 with \(r\) substitutions. The prefix has length at most \(N-r-1\), so the exclusions fit with room to spare. Products defining speeds have polynomial bit lengths. These bounds prioritize clarity over implementation size.

For prescribed phases the prefix is explicit, giving a many-one reduction. For the all-phase question let \(A_j\) be the oracle answer on the first \(j\) rows of the cover, padded to \(N-1\) by §3. These prefix queries have speeds bounded by \(2Nq^5\). By padding, \(A_0\) is true and \(A_{N-r}\) false, and the answers are monotone in \(j\). Prepare also \(B_j\), the oracle answer for the game replacement at prefix \(j\) and its next speed. The Boolean combination
\[
\bigvee_{0\le j<N-r} \bigl(A_j\land\neg A_{j+1}\land B_j\bigr)
\]
is exactly the quantified formula's answer. All queries are computable in advance. Alternatively binary search on the \(A_j\) uses \(O(\log N)\) bounded-speed queries before the single main query. Either version establishes the stated hardness for the exact threshold. The critical index depends only on the size bounds, cover and comparison, so logarithmic nonuniform advice per input length would also suffice for selecting a single query by using worst-case polynomial size bounds for that length.

### A many-one result with some prescribed starts

For the intermediate problem prescribe just the explicit prefix phases of §4 and the padding phases, leaving all exclusion rows independently universally quantified. The critical prefix is again polynomial-time computable. If the game is true, choose the same explicit \(x=3/(8N)\). For every choice of exclusion phases at most one residue is forbidden per row even at radius \(\delta+\eta\), since \(1/Q-2\delta\ge1/N^2>2\eta\). The game and the padding argument supply a time attaining at least \(\delta+\eta\). If the game is false, use the witness phases from §3 to bound the result by \(\delta-\eta\) as in §4. This gives a uniform many-one reduction, with membership by §1 after fixing the prescribed coordinates. The free phases could even be restricted to the same common grid as in §4, by rounding the adverse witnesses. In both this and the prescribed problem, only \(8r\) prefix phases are nonzero. To bound the total number of nonzero or free phases by \(k^\epsilon\), increase \(N\) in the size construction to its \(j\)-th power for a fixed integer \(j>1/\epsilon\), using the enlarged \(N\) throughout the sieve test. The same polynomial bound holds, while the total number of nonzero or free phases stays below \(9r\).

## 7. Reproduction and limits

Run **python3 -B check.py** inside this directory. It uses exact rational arithmetic. The checks exercise the cover, prefix, lift, padding and finite-game constructions on small examples. The quantified proof and asymptotic size arguments are mathematical arguments beyond the scope of finite checks. The nonadaptive reduction uses a negated oracle answer and must not be described as a uniform Karp reduction. The open problems here include that strengthening at the all-phase threshold and coNP-hardness for polynomially bounded speeds.



[Replay output](replay.txt) records 704 one-test checks on the four-copy mechanism and enumeration of the weight balances through \(d=100\). Direct interval sweeps check the original prescribed covers with \(N=96,480\). The nine three-variable examples each have 4,703 speeds and rounded phases on one grid. Eight include explicit successful times. For the unsatisfiable example the check enumerates the congruence obstruction and uses the general cover proof of §2, without a full sweep at the dilated height. No use of a conjectural ordinary lower bound or geometry-of-numbers reduction enters the exact-threshold proofs.
