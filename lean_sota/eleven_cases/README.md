# One more gap for the eleven-case family

15 December 2026 · Follow-up to the [primitive two-gap question](../2026-12-15_primitive_two_gap/README.md) and [the large blocker lists](../2026-12-15_blocker_rigidity/README.md).

For positive coprime integers $a,b$, put
$$
 C=3a+b,\qquad D=2a+2b,\qquad E=3a+2b,\qquad H=4a+2b,
 \qquad S=\{a,b,C,D,E,H\}.
$$
The order of $a,b$ matters. For the six distinct speeds take $a\ne b$. The proofs also allow the repeated speeds at $(1,1)$, keeping the target $1/8$.

Write $\|x\|$ for the distance to the nearest integer. A gap is a closed component of
$$
 Y=\{t\bmod 1:\|vt\|\ge1/8\ \text{for every }v\in S\},
$$
including a component consisting of a single point. Let
$$
 W(I)=\{w\in\mathbb Z:w>H,\ \|wt\|<1/8\ \text{for every }t\in I\}.
$$

**Theorem 1, checked in Lean.** A longest gap exists. For **each** longest gap $I$, one can choose an endpoint $z$ of a gap such that
$$
                    \|wz\|\ge 1/8\qquad(w\in W(I)).
$$
When $W(I)$ is nonempty this endpoint necessarily belongs to a different gap. The choice of $z$ precedes the choice of $w$.

**Why thousands move together.** Write $I=[s,t]$ in laps, $L=t-s$. Each blocker must spend the entire gap close to one integer $m_w$. As a result
$$
      wL<1/4,\qquad
      wL-1/8<wt-m_w<1/8.
$$
A long first gap makes the possible speeds nearly equal relative to $H$ and puts their phases close to the same side of the forbidden arc. For example, if $HL$ approaches $1/4$ then $w/H$ approaches 1 uniformly and the exit phases approach $1/8$. The additive relations make the next slower-safe interval arrive while all those phases are still together. Outside $(1,2)$ the proved bound $HL\ge11/56$ gives $11/(20H)\le14L/5$. At that displacement the signed phase lies between $11/20-1/8=17/40$ and $1/8+(9/5)(1/4)=23/40$. The proof below gives a quantitative version even away from the limiting case.

**[One choice for all ties](TIES.md).** If any longest gap has a blocker, the longest gap is unique up to reflection and a whole-lap translation. All tied longest gaps have the same blocker set. Thus **one fixed gap and one fixed time work even before choosing which longest gap to use**. This is [proved in Lean](Uniqueness.lean).

**Theorem 2, [checked in Lean](Adjacent.lean) with a [stronger fixed time](Further.lean).** Suppose $W(I)$ is nonempty. One of the two immediately adjacent gaps $J$ works **at every point** for every blocker. In ordinary time use this rule.

* Unless $(a,b)=(1,2)$, reflect $I$ if needed so its right end is an upper contact with $E$. With $I=[s,t]$, the very next gap $J$ starts at $z=t+1/(4E)$. Choose **$p=s+11/(20H)$**.
* For $(1,2)$ use $I=[9/40,15/64]$ after reflection. Here $J=[17/64,15/56]$ and choose $p=15/56$.

In both cases $p\in J$. If the construction used reflection, reflect the answer back as well. Here are the guarantees in laps.

| Where | Lean guarantee | [Sharp bounds](ADJACENT.md) |
|---|---:|---:|
| Every time in $J$ | $>7/24$ | $>19/56$ |
| Near endpoint $z$ | $>5/16$ | $>11/32$ |
| Fixed time $p$, except $(1,2)$ | $>17/40$ | [$>17/40$](SIDES.md) |
| Fixed time $p$ at $(1,2)$ | $\ge23/56$ | $23/56$ |

The sharpness arguments and the stronger first two bounds use further inequalities and exact checks. At $(1,2)$ even a free choice of slower-safe time cannot improve on $23/56$. With at least **three blockers**, the simple geometric condition $b\ge2a$ and $D|I|>3/16$ is automatic. [Seven small cases](SEVEN.md) account for every failure of that condition when blockers exist.

**[What if we choose the better side?](SIDES.md)** The $17/40$ bound is sharp even for the best point in the prescribed forward neighbor as the number of blockers grows. If we can pick the better of the two adjacent gaps, the limiting worst-case common clearance rises to $0.44755239\ldots$ lap. This last result is asymptotic.

**Try a pair.** The [exact solver](solve.py) checks four contacts, with direct formulas for the seven exceptions. It uses the stronger shift and computes the count and the achieved clearance without constructing the list of blockers. The [solver output](solver.txt) includes every original case.

~~~sh
python3 -B solve.py 2000000 20002001 --optimize --short-list
~~~

**[How close to half a lap?](OPTIMAL.md)** In the example with 49,704 blockers, the best minimum distance over the entire safe set is $47485943/100581283\approx0.472115$ laps. The optimal time is $78575987/100581283$ or its reflection. The count, optimum and uniqueness up to reflection are [checked in Lean](Example.lean). Along the sequence from the earlier work the optimum tends to $83/176$.

**[How many speeds must we test?](SHORT_LIST.md)** A fixed set of 38 of the 49,704 speeds recognizes every common clearance above $1/4$ lap at every real time. This is [checked in Lean](Compression.lean). In general, a logarithmic number of blockers suffices to recognize every short arc. The construction finds just 110 speeds for a list of $49{,}689{,}441{,}007{,}148{,}962$ blockers. The [counting method](OPTIMAL.md#5-counting-and-optimizing-without-enumerating-the-blockers) never has to write out that list.

**[What if the parameters have a common divisor?](DILATIONS.md)** The only failing direction is $b=2a$. A longest gap plus one more fails exactly when $b=2a$ and $6630\mid a$. If the two gaps can be chosen freely, failure requires and is implied by $b=2a$ and $218790\mid a$. Even the counterexamples have only positive-length gaps.

These results concern this family. The primitive two-gap conjecture for arbitrary cores remains open.

## Why the number of blockers drops out

For calculations use scaled time $x=8t$. In this convention a speed $v$ clears in strips
$8k+1\le vx\le 8k+7$. Write the longest gap as $[s,t]$ in **scaled** units and let $L=t-s$.

For a positive speed to block the entire interval it must stay in one open forbidden strip. Thus, for some integer $m$ depending on the speed,
$$
       -1<ws-8m,\qquad wt-8m<1,\qquad wL<2.                 \tag{1}
$$
At the right endpoint all blockers have signed phases in the same interval $(wL-1,1)$. After another $r$ units of scaled time,
$$
          w(L+r)-1 < w(t+r)-8m < 1+wr.                       \tag{2}
$$
The integer $m$ has disappeared from the bounds. For instance, every $r\ge0$ with
$2/H-L\le r\le3L$ places **every** blocker strictly inside a safe strip. There is a reflected statement at the left endpoint. This elementary observation works for any slower core at target $1/8$.

For the eleven original cores, after reflecting as necessary, the right end is a contact with $E$ and $DL>3/2$. The next gap begins at
$$
                 z=t+2/E
$$
in scaled time, a jump of $1/(4E)$ in ordinary time. The other five slower speeds stay in their strips during the jump. Since $EL>3/2$ and $w>H>E$, formula (2) gives
$$
                 5/2 < wz-8m < 11/3.
$$
Here $w/E<4/3$ follows from (1). Thus the new endpoint gives more than $5/16$ of a lap even for **real** blockers. If we keep going throughout the next gap, its length is at most $L$. The upper bound only grows by $wL<2$, so the whole gap gives more than $7/24$ of a lap.

For the fixed time $p=s+22/(5H)$ in these units, we prove $HL\ge11/7$ outside $(1,2)$. Thus $p-s\le14L/5$ and
$$
                17/5 < wp-8m < 23/5.
$$
Every blocker lies within $3/40$ lap of the antipode. The proof that the slower runners permit this longer move is in [the fixed-time argument](SIDES.md#1-the-constant-displacement) and [Further.lean](Further.lean). An earlier displacement $p_0=\max(z,s+30/(7H))$ gives $>23/56$ outside $(1,2)$ from the local width condition alone. That version is [proved in the jump argument](SEVEN.md#4-the-explicit-displacement) and [checked in Lean](Jump.lean).

The essential question is whether the slower runners permit the jump. The additive identities answer it. The [earlier density calculation](../2026-12-15_blocker_rigidity/README.md#5-the-11-case-family-gives-the-opposite-behaviour) is compatible with this argument. Speeds can be spread over many residue classes while their phases at one particular time all lie in a short arc.

**[A test for any slower core](WINDOWS.md).** Allow any faster real speed and any initial phase compatible with blocking the first gap. For a second gap at displacements $[u,v]$ from the first start in scaled time, the exact criterion for defeating all such possibilities is $(Hv-2,2u/L)\cap8\mathbb Z=\varnothing$. The same proof works with any target denominator. On the earlier 8,087 inputs, this argument finds a single time in 7,295 cases before looking at the blocker lists.

## 1. The local geometry

Suppose $b\ge2a$ and $DL>3/2$. This step needs neither integrality nor coprimality of $a,b$. At the start take $x=as\bmod8$, $y=bs\bmod8$. Use indices $i,j,k,l$ for the four strips containing
$$
 c=3x+y,\qquad d=2x+2y,\qquad e=3x+2y,\qquad h=4x+2y.
$$
For example $8i+1\le c$ and $c+CL\le8i+7$. Throughout, $1\le x\le x+aL\le7$ and similarly for $y$.

The following integer bounds come straight from the additive relations. In fact $HL>3/2$ suffices for the middle column.

| Identity | Bounds when $HL>3/2$ | Improvement when $DL>3/2$ |
|---|---|---|
| $2H=2C+D$ | $0\le2l-2i-j\le1$ | |
| $3D=2b+2E$ | $-1\le3j-2k\le2$ | |
| $b+C=E$ | $-1\le i-k\le0$ | |
| $H=4a+2b$ | $1\le l\le4$ | |
| $4a+D=2C$ | $-3\le j-2i\le0$ | |
| $2D=2b+H$ | $-1\le2j-l\le2$ | $0\le2j-l\le1$ |

To verify a row, suppose the common speed sum is $V$, with $p$ summands on the left and $q$ on the right, counted with multiplicity. Let $u$ be the difference of the sums of strip indices. Compare the upper walls at the end on each side with the lower walls at the start on the other. This gives
$$
             q-7p+VL\le8u\le7q-p-VL.
$$
Use $D>H/2$ and $C>H/2$. The first five rows and the weaker last row leave
$1112,1122,2223,2233,1222,2123$ in compact notation. The stronger last row removes the last two. This can be checked by taking $l=1,\ldots,4$, then $j$ from the last row, $i$ from the first, and $k$ from the second and third.

Reflection of the segment changes the labels to $(3-i,3-j,4-k,5-l)$. Orient the four remaining possibilities as $1112$ or $2223$. Put $\theta=e-e_0$ with the following values.

| Cell | $e_0$ | Lower bound | $x$ range | Next lower $E$ wall |
|---|---:|---|---|---:|
| $1112$ | $53/4$ | $h\ge17,\ y\ge1$ | $15/4-\theta\le x\le15/4+\theta/3$ | $17$ |
| $2223$ | $85/4$ | $c,d\ge17$ | $17/4-\theta/3\le x\le17/4+\theta$ | $25$ |

Here $0\le\theta\le7/4-EL<1/4$. To reach the next lower $E$ wall, move by
$T=(15/4-\theta)/E$ from the start. The new first coordinate is $X=x+aT$ with $a/E\le1/7$. In the first row $2\le X\le13/3$ and in the second $11/3\le X\le6$. For example the first upper bound follows from
$15/4+\theta/3+(15/4-\theta)/7\le13/3$.
Substituting $Y=(17-3X)/2$ or $(25-3X)/2$ shows directly that $X,Y,3X+Y,2X+2Y,4X+2Y$ are all in their original strips.

Since all five increase, they cleared throughout the movement. The first gap must reach the old upper $E$ wall, by maximality. Until the new lower wall is reached, $E$ forbids the entire intervening open interval. This proves $s+T=t+2/E$ and proves adjacency. Applying (2) finishes the local argument.

## 2. One orbit point gives a lower bound

Let $f$ be the least nonnegative residue of $15b-4a$ modulo 32. Set
$$
 \rho=\frac{f}{2H},\qquad (x,y)=(15/4-\rho,1+2\rho).
$$
Then $bx-ay=(15b-4a-f)/4\in8\mathbb Z$. Because $a,b$ are coprime, this point belongs to the scaled orbit. Indeed if $pa+qb=1$, take $s=px+qy$.

At this point $h=17$ and $e=53/4+\rho$. If $\rho\le7/4$, we can move in direction $(a,b)$ for
$$
                 L_0=\frac{7/4-\rho}{E}
                     =\frac{7H-2f}{4HE}                         \tag{3}
$$
while staying in cell $1112$. To check the strips, let $u=aL_0,v=bL_0$. Substitute the displayed $x,y$ in the six lower walls at the start and $x+u,y+v$ in the upper walls at the end. All follow from $\rho,u,v\ge0$ and $3u+2v=7/4-\rho$. In particular the $E$ upper wall is attained. This is the sole use of coprimality in the analytic part of Theorem 1.

## 3. Three rules and a finite complement

Each rule implies $L_0>0$ and hence $L\ge L_0$ for every longest gap.

1. **Width.** If $7H\ge8E+2f$, then $HL_0\ge2$. Equation (1) excludes all blockers.
2. **Early endpoint.** Suppose $a\le b\le3a$ and $35CH\ge24HE+10fC$. Then $5CL_0\ge6$, so $w<5C/3$. At scaled time $9/C$ the phases of $a,b$ are in $[1,7]$ and those of $C,D,E,H$ are in $[9,15]$. The phase of $w$ is strictly between 9 and 15. This one endpoint works even before testing the individual phases of blockers.
3. **Neighbor.** Suppose $b\ge2a$ and $H(b-2a)>fD$. Substituting (3) gives $DL_0>3/2$. Apply Section 1.

For $b\ge2a+31$ rule 3 holds, since $H>D$ and $f\le31$. For $a\ge88$ and $b<2a+31$, rule 1 holds if $b<a$, since it is equivalent to $2a-b\ge f$. Otherwise $a\le b\le3a$, $33a-13b\ge213$ and $2H\ge3C$. Thus $(35C-24E)H=(33a-13b)H\ge310C$, giving rule 2.

The remaining triangle $1\le a<88,\ 1\le b<2a+31$ has 6,264 coprime pairs. The three rules in order handle 3,901, 1,519 and 506. For the other 338, [the table](Eleven/Table.lean) gives rational certificates $(b,l,m,d,p,f')$ on row $a$. Each supplies a safe interval $[l/d,(l+m)/d]$ and a proposed endpoint $p/f'$. Only the lower bound $L\ge m/d$ is needed.

* In 48 cases no integer $w>H$ satisfies $wm<2d$.
* In 287 more, the proposed endpoint clears every integer in this range.
* For $(1,2),(1,6),(4,3)$ a further contact check disposes of any speed in the range bad at the proposed endpoint. Every longest gap starts at $(8j+1)/v$ modulo 8, with $v\in S$ and $0\le j<v$. Test whether the next $m/d$ units are safe for $S$. If so, the speed must clear at least one end of this shorter interval. This is sufficient even when several gaps tie for longest.

For instance, at $(1,2)$ the first longest gap is $[9/5,15/8]$ in scaled units. Only $9,13$ block it. The next gap $[17/8,15/7]$ clears both throughout. The other two exceptional pairs have no blockers of longest gaps. This completes Theorem 1.

## Checks and data

* [Eleven.lean](Eleven.lean) states the theorem in ordinary laps. [Gaps](Eleven/Gaps.lean) identifies gaps with maximal closed intervals in the periodic lift. [Basic](Eleven/Basic.lean) proves the strict open-strip blocking criterion. [Intervals](Eleven/Intervals.lean) proves existence and contact lemmas. [Geometry](Eleven/Geometry.lean), [Transfer](Eleven/Transfer.lean), [Corner](Eleven/Corner.lean) and [Rules](Eleven/Rules.lean) prove the analytic steps.
* [Residue](Eleven/Residue.lean), [Contact](Eleven/Contact.lean), [Certificate](Eleven/Certificate.lean) and [Table](Eleven/Table.lean) prove soundness and coverage by kernel computation. The Python generator has no trusted role in the Lean proof.
* [Adjacent.lean](Adjacent.lean) gives the adjacent gap and the earlier common time. [Further.lean](Further.lean) proves the stronger fixed shift in ordinary laps. [Jump.lean](Jump.lean) handles the width criterion for all real speeds. [Classify](Seven/Classify.lean), [Combine](Seven/Combine.lean) and [the seven-row calculation](Seven/Rows.lean) remove the width criterion. [The proof guide](SEVEN.md#5-the-kernel-check) explains the finite reduction to six possible contacts.
* [Examples](examples.txt) gives both gaps, the blockers and the worst clearance over the whole partner for each of the original eleven, in ordinary units. All eleven fall under rule 3. It also gives the large example and the sharpness sequence.

The [verification guide](CHECKS.md) lists the proof commands and reproduces the calculations. The Lean checks use the repository's existing Lean 4.36.0 and mathlib build. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. No external search results or native decision axioms are needed.

~~~sh
bash check_lean.sh
bash check_lean.sh --deep
bash check_data.sh
~~~
