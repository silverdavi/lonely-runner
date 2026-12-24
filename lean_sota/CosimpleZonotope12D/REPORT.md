# A rigid cosimple zonotope of dimension 12

**Private research note · 24 December 2026 · Lean 4 checked**

There is a 12-dimensional cosimple lattice zonotope with 14 generators containing no translate of a strong lonely runner zonotope of the same dimension. In fact every spanning, cosimple list of nonzero lattice vectors whose zonotope fits inside by translation equals the original list up to permutation and signs. [Lean statement](Punctured.lean#L1698) · [Rigidity theorem](Punctured.lean#L1457) · [Kernel output](lean-check.txt)

[Blanco, Criado and Santos, Question 1.17](https://arxiv.org/pdf/2603.24784v4#page=8) asked whether containment always holds. Their [Figure 3 and Corollary 4.11](https://arxiv.org/pdf/2603.24784v4#page=26) obstruct certain operations on generators. [Cinna Davis's proof](https://itsdavis.com/solved-conjectures/results/cosimple-zonotope-containment/proof/) settled arbitrary translated containment with an explicit example in dimension 36. This note reduces that explicit dimension by a factor of three. The key changes are a sharp bound of five triples using their weights, a second way to separate labels, and a smaller Gale diagram. No claim of global minimality is made.

## Construction

Let
$$
 B=\{(x,y)\in\mathbb Z^2:x^2+xy+y^2<9\}\setminus\{(1,-1),(-1,1)\}.
$$
There are 29 points. Both coordinates have absolute value at most 3 by completing the square. In triangular lattice coordinates this is the open disk of radius 3 with one antipodal pair removed. Take the following representatives of its nonzero antipodal pairs, in order.

~~~
(1,0) (0,1) (1,1) (1,-2) (0,2) (1,-3) (1,2)
(2,-3) (2,-2) (2,-1) (2,0) (2,1) (3,-2) (3,-1)
~~~

Use these rows as a matrix $A$. In $\mathbb Z^{14}/A\mathbb Z^2$ take the coordinate images $U=(u_x)$. The two initial rows form an identity matrix. Thus the last 12 images are the standard basis in a lattice identification with $\mathbb Z^{12}$ and the two other images are the negatives of the corresponding columns of the last 12 rows. All 14 vectors are nonzero and pairwise nonparallel. Evaluating $x+7y$ on the representatives yields a dependence with nonzero coefficients of distinct absolute values. This is cosimplicity.

For any list $V$, write $Z[V]=\sum_{v\in V}[0,v]$. Suppose that $t+Z[W]\subseteq Z[U]$ for a spanning cosimple list $W$ of $m$ nonzero lattice vectors, with cosimple dependence $\lambda$.

## A sharp weighted intersection lemma

Consider multisets of size three on a finite alphabet with distinct real weights. Suppose every multiset has weight sum zero and any two multisets intersect in exactly one occurrence. **Five multisets force a common symbol.**

Assume there is no common symbol. Every symbol $a$ occurs in at most three multisets since a multiset omitting $a$ must meet all those containing it in different symbols. If every symbol occurs in at most two multisets, a given multiset meets at most three others.

There must therefore be three multisets containing $a$ and two omitting it. Let $b$ be the intersection of the two omitting it. At most one of the three containing $a$ contains $b$. Pick two others through $a$. They meet the two through $b$ in a two-by-two array of four distinct symbols, because two through $a$ meet only in $a$ and two through $b$ meet only in $b$. Summing the weights of the first pair of multisets and subtracting those of the second pair gives twice the difference between the weights of $a$ and $b$. It vanishes, contradicting injectivity.

Four do not suffice. Use the zero-sum triples of weights $(3,5,-8)$, $(1,3,-4)$, $(1,5,-6)$ and $(1,-8,7)$. The [Lean lemma](Punctured.lean#L244) proves the five-set implication.

## From widths to labels

We use Davis's width argument. An integral functional is specified by $h\in\mathbb Z^{14}$ with $A^T h=0$, its values on $U$. Let $\Phi(h)$ give its evaluations on $W$. For $h\ne0$,
$$
 3\le\|\Phi(h)\|_1\le\|h\|_1.
$$
The upper bound is comparison of widths under containment. The lower follows from spanning and the impossibility of a nonzero integer vector of norm one or two orthogonal to $\lambda$.

Write $e_{-x}=-e_x$ for signed coordinates. An unordered triple of nonzero points summing to zero yields $h=e_x+e_y+e_z$ of norm three. Distinct triples through $x$ yield differences of norm four. Their image differences have even norm by parity, hence also norm four. Consequently their images, regarded as multisets of three signed units, have intersection size one. The signed units carry the injective weights $\pm\lambda_j$, with image weight zero.

Through each nonzero point there are at least five triples, repetitions allowed. Among the 14 representatives the counts 5, 6, 7 and 9 occur respectively 6, 2, 4 and 2 times. The weighted lemma therefore gives a unique common signed unit $\sigma(x)$, and $\sigma(-x)=-\sigma(x)$.

For distinct nonzero $x,y$, either of the following tests proves their labels distinct.

* If $x-y\in B$, the triple $(x,-y,y-x)$ cannot have opposite signed units in its image.
* If distinct triples through $u$ contain $x$ and $y$ respectively, their images share only $\sigma(u)$. Thus $\sigma(x)=\sigma(y)$ would force $\sigma(x)=\sigma(y)=\sigma(u)$. It suffices for the first test to separate $u$ from either $x$ or $y$.

The [second test](Punctured.lean#L646) matters because the puncture removes the difference of the two basis points. For example $(1,0)$ and $(0,1)$ are separated using $u=(1,1)$.

Let $P e_x=\sigma(x)$. A triple with three distinct labels gives $\Phi(h)=Ph$ since the three signed units exhaust its image. Write $b_1,b_2$ for the basis points and set
$$
 R_x=e_x-x_1e_{b_1}-x_2e_{b_2}.
$$
The equality for $R_x$ follows inductively from a split $x=y+z$ with $R_y,R_z$ already settled and the three labels for $(y,z,-x)$ distinct. It holds initially on the signed basis and zero. The [finite certificate](Punctured.lean#L774) supplies all 24 remaining splits. Of the 72 pair tests, 29 use the first test and 43 use the second. The $R_x$ span the space of integral functionals as a group, so $\Phi=P$ there. Equivalently,
$$
 w_j=\sum_x \sigma(x)_j u_x,
$$
where the sum runs over the representatives.

## Ruling out the last possible grouping

All $m$ coordinates must occur, since each $w_j$ is nonzero. Spanning and dependence imply $13\le m\le14$. At $m=14$ the assignment is a signed permutation. Suppose $m=13$. Then $P^T\lambda$ lies in the dependence space of $U$, so it is the restriction of a real linear form $f$ on $B$. On $B$ the form takes precisely 27 distinct values, vanishing only at zero.

Take a nonzero difference $d$ between two points with the same value. The directed edges $x\to x+d$ within $B$ form paths of constant value, so there are at most $29-27=2$ edges. Up to sign, the nonzero differences with one or two representations are exactly
$$
 (0,5),(2,-6),(2,4),(3,-6),(3,3),(4,-6),
 (4,2),(5,-5),(5,0),(6,-4),(6,-3),(6,-2).
$$
Each is parallel to a nonzero point of $B$. In particular $(5,-5)$ is parallel to $(2,-2)$ despite deletion of $(1,-1)$. That would force another zero of $f$, a contradiction. This proves rigidity. The cofactor dependence of any strong lonely runner list gives a spanning cosimple list with 13 generators, ruling out its containment.

## Verification and scope

The [standalone Lean file](Punctured.lean) adapts the [MIT-licensed original by Cinna Davis and OpenAI Codex](https://github.com/1337isnot1337/solved-conjectures/blob/018a0c0abe4f9dc2893a243a117bd18b4736949a/lean/Conjectures/CosimpleZonotopeContainment.lean). Preserve the [license](LICENSE-Davis.txt) with it. Lean 4.36.0 and Mathlib v4.36.0 checked the main theorem, rigidity and weighted lemma with only the three standard axioms. There are no proof holes, custom axioms, or native decision procedures. A separate integer replay verifies the geometric certificates. The Lean proof has no dependency on Python or C++.

Run in this directory using the cached Mathlib installation, or use `lake env lean Punctured.lean` inside a project pinned to Mathlib v4.36.0.

~~~sh
./check.sh
python3 verify_geometry.py
c++ -std=c++17 -O3 census.cpp -o census
./census
~~~

[Lean output](lean-check.txt) · [Integer replay](geometry.txt) · [Census](census.txt)

**Scope of the search.** The separate [C++ enumeration](census.cpp) tested every nonempty antipodal selection in $[-3,3]^2$ with up to 14 representatives. It imposes the five-triple condition and excludes projection directions yielding exactly one pair collision up to signs and no zero. Of 12,236,829 selections with at most 13 representatives, only 24 passed the first test and none passed both. At 14 representatives six passed both. This limits direct shrinking by these criteria in this square. The enumeration is outside the Lean theorem. It leaves open smaller examples using different arguments or diagrams.

The result concerns a proposed geometric containment principle. It has no ordinary LRC clearance claim and uses no private ordinary-LRC lemmas. The alternative Euclidean ball benchmark in [Kahlon's paper](https://arxiv.org/abs/2612.13569) was not pursued after the containment target was reached.
