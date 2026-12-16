# A sharp guarantee throughout one neighboring gap

Use [the notation of the main proof](README.md). The six speeds are $a,b,C,D,E,H$ and the parameter pair is positive and coprime. All times and phase calculations below are scaled by 8. Write $|x|_8=\min_{j\in\mathbb Z}|x-8j|$.

**Theorem.** Given any longest gap $I$ with at least one integer blocker, we can choose one of its two immediate neighbors $J$ meeting all three guarantees. Each applies simultaneously to every $w\in W(I)$.

| Where in the same $J$ | Scaled distance | Ordinary distance |
|---|---:|---:|
| Everywhere | $>19/7$ | $>19/56$ |
| The endpoint next to $I$ | $>11/4$ | $>11/32$ |
| One common point chosen in advance | $\ge23/7$ | $\ge23/56$ |

All three constants are sharp. For the last guarantee one cannot improve the constant even by searching the entire safe set.

The [Lean theorem](Adjacent.lean) proves the common-point bound of $23/56$ and gives $>7/24$ throughout the same neighbor and $>5/16$ at the near endpoint. This note sharpens the latter two constants by a separate computer-assisted proof. All three rows use the same [explicit choice](SEVEN.md), including in the finite range.

The [fixed-time refinement](SIDES.md) gives a stronger third row if we exclude $(1,2)$. It also treats the choice of side when heights grow.

## 1. Reduction to three possible cells

Write $I=[s,t]$, $L=t-s$, $n=b-2a$, $f=(15b-4a)\bmod32$. As in the main proof,
$$
     HL<2,\qquad EL\ge 7/4-f/(2H)                           \tag{1}
$$
whenever the second bound is positive. If $n\le-31$, the width rule already precludes a blocker. The two ranges for our analytic argument are

* $n\ge31$, with $H\ge434$ when $a\ge8$, or $H\ge8192$ when $a\le7$.
* $|n|\le30$ and $H\ge8192$.

In the first range $DL>3/2$ by the neighbor rule. In both ranges $HL>3/2$ by (1). By the strip-index bounds in Section 1 of the main proof we may reflect to give one of the following three cells. Coordinates $x,y$ denote $as,bs$ reduced modulo 8. Lowercase $c,d,e,h$ in the table refer to their linear forms at the start, with the strip indices retained.

| Name | Cell | Corner | Incoming walls | Outgoing wall for a long crossing |
|---|---|---|---|---|
| $P$ | $1112$ | $(15/4,1)$ | $h=17,\ y=1$ | $e=15$ |
| $Q$ | $2223$ | $(17/4,17/4)$ | $c=17,\ d=17$ | $e=23$ |
| $R$ | $2123$ | $(23/4,1)$ | $h=25,\ y=1$ | $d=15$ |

Cell $R$ is possible only in the second range. Section 2 proves that this cell has no integer blocker under the stated assumptions. Readers interested in long lists of blockers can go directly to Section 3. For $b\ge2a+31$ the issue in Section 2 never arises.

## 2. Why the third cell has no blocker

Assume $|n|\le30$, $H\ge8192$ and $I$ starts in $R$. Then $a>1000$, $7a/4\le b\le3a$, $E>7000$, $D/H<0.76$, and $n\ne0$ by coprimality. Write
$$
 h=25+p,\quad y=1+Y,\quad x=23/4+p/4-Y/2,\qquad
 \eta=p/2+Y,\quad p,Y\ge0.
$$
Here $d=27/2+\eta$, so $DL\le3/2-\eta$. Combining with (1) gives
$$
          2E\eta\le D f/H-n <54,\qquad \eta<54/14000.        \tag{2}
$$
We used $7D-6E=2n$. All first coordinates except $h,y$ are strictly above their lower walls. Thus maximality requires $p=0$ or $Y=0$. Also $d$ must reach 15 at the exit. Indeed $x+aL<7$ since $aL<2a/H\le1/2$, and each of $y,c,e,h$ starts more than 2 below its upper wall and increases by less than 2. Hence $DL=3/2-\eta$.

Suppose $w=H+r$ blocks $I$, with $r$ a positive integer. Write
$$
 ws\equiv -1+u\pmod8,\qquad 0<u<\delta=2-wL.
$$
From (1),
$$
        4E\delta\le2(n+f)-r(7-2f/H).
$$
Consequently $r\le17$ and $\delta\le61/(2E)$. At the start we have
$$
 ns\equiv -21/2+2Y-p/2,\qquad
 rs\equiv -2+u-p\pmod8.
$$
Compute $2nr s$ in the two orders. The small error
$$
 Z=4rY+(2n-r)p-2nu
 \quad\text{satisfies}\quad 11r+4n+Z\in16\mathbb Z.
$$
It is an integer, and
$$
 |Z|\le154\eta+60\delta<
             \frac{154\cdot54+60\cdot61}{14000}<1.
$$
Thus $Z=0$ and $r=4k$ with $k\ge1$ and $k\equiv n\pmod4$.

There is a second integer
$$
              q=HY-bp\equiv23b-4a\pmod{32},
$$
since $4(bx-ay)\in32\mathbb Z$. In particular $q\equiv n\pmod2$. Computing $4nr(as)$ and $4na(rs)$ modulo $32n$ and using $Z=0$ gives
$$
             23rn+8an-rq\in32n\mathbb Z,\qquad n\mid r q.       \tag{3}
$$
For clarity, before eliminating $u$ the expression on the left is
$23rn+8an+(rn+4an)p-2rnY-4anu$.

We now have two strict sign conditions. Substitute $Z=0$ in $u$ and use $DL=3/2-\eta$ in the remaining slack to obtain
$$
 u=\frac{2rY}{n}+\left(1-\frac r{2n}\right)p>0,\qquad
 D(\delta-u)=\left(n-\frac{3r}{2}\right)\left(1+\frac qn\right)>0.       \tag{4}
$$
The second identity uses $2D-n=3H/2$ and $D+n=3b$. If $p=Y=0$, then $u=0$. If $Y>0$, then $p=0$ and $u>0$ forces $n>0$. If $p>0$, then $Y=0$, $q<0$ and $n<0$ would make the second product negative. Thus $n>0$ in all remaining cases.

Since $D/H=3/4+n/(2H)$, we have $4Df/H<94$. From (2), using $E/H\ge7/8$ when $n>0$ and $E/b\ge3$, it follows that
$$
 \begin{array}{ll}
 4n+7|q|<94  & (q>0),\\
 4n+12|q|<94 & (q<0).
 \end{array}                                                 \tag{5}
$$

* If $n>6k$, then $4\nmid n$ because $4\mid n$ would imply $4\mid k$ and $n>24$, contradicting (5). Thus (3) implies $n\mid kq$. For odd $n$ cancel 4. For $n$ twice an odd number use that $q$ is even. If $k=1$, then $n\ge9$ since $n\equiv1\pmod4$, and $|q|\ge n$. If $k\ge2$, then $n\ge13$ and $|q|\ge n/k>6$. Both contradict (5).
* Otherwise (4) requires $n<6k$, $q<-n$ and $p>0$. Then $u>0$ implies $n>2k$. As $n\equiv k\pmod4$, we have $n\ge5$. Parity gives $|q|\ge n+2$, contradicting $4n+12|q|<94$.

This proves the exclusion. The two arithmetic restrictions in (3) and (4) matter precisely where a short geometric jump may be unavailable.

## 3. The neighboring gap in the central cells

In $P$ and $Q$ write $(x_0,y_0)$ for the corner, $\Delta=x-x_0$ and $\theta=e-(3x_0+2y_0)$. Then
$$
 0\le\theta\le 7/4-EL\le \frac{31}{2H}\le\frac1{28}.
$$
The coordinate bounds from the main proof give $-\theta\le\Delta\le\theta/3$ in $P$ and $-\theta/3\le\Delta\le\theta$ in $Q$.

We may use the jump from the main proof even in the second range with $b<2a$. In that case $a/E\le2/13$ and $\theta<1/40$. For cell $P$ the only tighter check needed is
$$
             15/4+\theta/3+(15/4-\theta)\,2/13<13/3.
$$
For $Q$ the new first coordinate is between $11/3$ and 6 using the same inequalities. Thus
$$
     EL=7/4-\theta,\qquad J=[t+2/E,s+T],\qquad
     T=L+2/E+M,\quad 0\le M=|J|\le L.
$$
Here and below $|J|$ denotes length. At its entrance the indices of $c,d,h$ have stayed the same. They remain so across $J$.

Fix a blocker with $ws-8m=-1+u$, $0<u<2-wL$. At the left end of $J$,
$$
       w(t+2/E)-8m>-1+E(L+2/E)=11/4-\theta\ge19/7.
$$
It remains to show $w(s+T)-8m<37/7$. A sufficient condition is $T\le22L/7$, since
$$
       w(s+T)-8m<1+w(T-L)\le1+2(15/7)=37/7.                \tag{6}
$$
Use the $C$ upper wall for $P$ or the $H$ upper wall for $Q$. At entry $c\ge49/4-\theta$ in $P$ and $h\ge51/2+2\theta/3$ in $Q$, so
$$
     CT\le11/4+\theta\quad(P),\qquad
     HT\le11/2-2\theta/3\quad(Q).                             \tag{7}
$$
Thus $T\le22L/7$ follows, respectively, from
$$
 (18H+15a)\theta\le231a/4,\qquad
 (52H+14a)\theta\le231a/2.
$$
Both hold whenever $a\ge8$, by $\theta\le31/(2H)$ and $H\ge434$. This proves the entire-gap bound for those parameters.

### Small first coordinate

It remains to handle $a\le7$ and $H\ge8192$. Suppose $w(s+T)-8m\ge37/7$. By (6) and $M\le L$,
$$
       w(2/E+L)>30/7,\qquad w>8E/7.
$$
The integer $c_* = 7w-8E$ satisfies $0<c_*<4w\theta<72$, using $wL<2$ and $EL=7/4-\theta$.

Compute $28a(ws)-32a(Es)=4c_*(as)$. Substituting the corner and the blocker phase gives an integer
$$
 B=28au-32a\theta-4c_*\Delta
 \equiv 4a+j c_* \pmod{32},
 \qquad j=15\ (P),\quad j=17\ (Q).
$$
The bounds on $u$ give the strict interval
$$
             -32a\theta-4c_*\Delta < B < -4c_*(\Delta+aL).
$$
Since $|\Delta|\le\theta$ and $(32\cdot7+4\cdot72)31/(2\cdot8192)<1$, this integer is zero. In particular $\Delta<-aL$.

**In $Q$**, this would give $\theta>3aL$. Consider the time $s+2L+2/E$, exactly $L$ after the start of $J$. The first coordinate there is
$$
 X=17/4+\Delta+a(2L+2/E),\qquad
             17/4-\theta/3<X<17/4+\theta.
$$
The upper bound follows from $a(L+2/E)<3aL$ since $EL>1$. The $E$ form there is $107/4-\theta$. Substitution of $Y=(107/4-\theta-3X)/2$ gives $Y<7$, $3X+Y<23$, $2X+2Y<23$, $4X+2Y<31$. Both $X$ and the $E$ form are strictly below their own upper walls as well. All coordinates have increased from the entrance of $J$. Thus $J$ could continue past length $L$, a contradiction.

**In $P$**, $\Delta<0$ forces entry on $h=17$ and $\Delta=-\theta$. Indeed $y=1+(\theta-3\Delta)/2>1$ and the other lower walls are slack. From $B=0$ and $u>0$ we get $c_*<8a$. Since $c_*\equiv4a\pmod{32}$ and $a\le7$, we must have $c_*=4a$ and $7u=4\theta$.

Now $7w=8E+4a=16C-20a$. If $\theta<11a/(2H)$, then the first bound in (7) gives
$$
       7(u+wT)\le4\theta+(16-20a/C)(11/4+\theta)<44
$$
because $C-a=H/2$. If $\theta\ge11a/(2H)$, use $T\le2L+2/E$ instead to get
$$
       7(u+wT)\le44-12\theta+4a(11/2-2\theta)/E<44,
$$
where $H<3E$. Both inequalities contradict $w(s+T)-8m\ge37/7$. This finishes the analytic ranges.

## 4. Two stronger choices inside this same neighbor

The argument below applies to both analytic ranges in Section 1. Write $z=t+2/E$ for the nearer endpoint of $J$, $r=w-H\ge1$ and $ws-8m=-1+u$ as before.

### The near endpoint

By $EL>3/2$ the phase at $z$ is below $11/3$. Suppose it were at most $11/4$. Using $z=s+(15/4-\theta)/E$ gives
$$
       u+(a+r)(15/4-\theta)/E\le\theta .
$$
Thus $u<\theta$ and $a+r\le4$, since $E\theta\le31/2$ and $15/4-\theta\ge26/7$. Compare $a(rs)$ with $r(as)$ modulo 8. As $Hs\equiv h\pmod8$ with $h=17+\theta+\Delta$ or $51/2+\theta+\Delta$, we obtain
$$
 4a(u-\theta)-4(a+r)\Delta
     \equiv\begin{cases}
        8a+15r & (P),\\
        10a+17r & (Q)
     \end{cases}\pmod{32}.
$$
The left side has absolute value strictly less than $4(2a+r)\theta\le1$. It must be zero, but neither residue vanishes for any of the six positive pairs with $a+r\le4$. This proves the near-endpoint bound.

### One common point

Take the later of $z$ and $s+30/(7H)$. This time belongs to $J$. To verify the only nontrivial case, suppose $s+30/(7H)>z$. We have
$a/H\le2/15$, $b/H<1/2$, $C/H\le19/30$, and $D,E<H$. By time $s+30/(7H)$ the increases in $x,y,c,d,e,h$ are therefore bounded by $4/7,15/7,19/7,30/7,30/7,30/7$. Substitute the entry bounds from Section 3. In $P$, for instance, $c$ is at most
$49/4+\theta+19/7\le15$. The remaining upper walls have slack. In $Q$ the upper walls all have slack. Since the six phases increase and already clear at $z$, this proves the claim.

For the chosen time $s+T_0$, we have $30/(7H)\le T_0\le20L/7$. The upper bound follows from $HL>3/2$ and $1+2/(EL)<20/7$. Hence
$$
           23/7=-1+30/7<w(s+T_0)-8m<1+2(20/7-1)=33/7.
$$
This yields more than $23/56$ of a lap in the analytic ranges. Equality can occur in the finite complement.

## 5. Finite complement and reproducibility

Only the following positive coprime pairs remain.
$$
 H<8192,\quad b>2a-31,\quad
       (H<434\ \text{or}\ a\le7\ \text{or}\ b\le2a+30).
$$
For each such pair one must check all tied longest gaps and all $H<w<2/L$. The [C++ check](neighbors.cpp) starts a component at every possible lower contact $(8k+1)/v$ in $[0,8)$ which clears every speed. It keeps one representative of a tie. The smallest upper wall among the current strips gives the right contact. The [Python check](neighbors.py) constructs components by successive rational interval intersection and uses an independent blocking test.

For $J=[p,q]$ and $j=\lfloor wp/8\rfloor$, the minimum scaled distance on $J$ is
$$
              \max(0,\min(wp-8j,8j+8-wq)).
$$
Minimize this quantity over $W(I)$ separately for each neighbor. To test the common point once the entire gap clears, intersect $J$ with the intervals
$$
                  [(8j+23/7)/w,(8j+33/7)/w]
$$
for all these $w$, with $j$ computed for each speed. Test the near endpoint directly. As a consistency check, among neighbors passing all three tests we take the larger whole-gap score, breaking ties on the left. Both programs also independently verify the designated neighbor, its jump length and the **specific** choice of common time in [Section 4](#4-two-stronger-choices-inside-this-same-neighbor). At $(1,2)$ the choice is the far endpoint $15/7$ in the indicated orientation. The resulting guarantee does not require optimizing between neighbors or over time. Every calculation in the finite proof is exact. In C++ a contact has denominator at most $H$ and numerator at most $8H$. An unreduced length has denominator at most $H^2$, so $w<2H^2$. The products with contact numerators fit in signed 64 bits. Rational comparisons and the scaled blocking test use 128-bit products.

The [summary](neighbors.txt) counts 58,185 pairs, 220,321,776 components and 116,370 longest gaps. Of these, 33,554 have blockers. The smallest winning whole-gap distance is $2677/986>19/7$ at $(1,3941)$. The smallest near-endpoint distance is $4462/1621>11/4$ at $(3,4048)$. Among the pairs other than $(1,2)$, the smallest scaled clearance for the explicit common time is $188950814/57479639>23/7$. The listed formulas verify strict inequalities against real blockers at the weaker levels specified in [the jump theorem](SEVEN.md).

~~~sh
mkdir -p .build
c++ -O3 -std=c++17 neighbors.cpp -o .build/neighbors
.build/neighbors | diff -u neighbors.txt -
python3 -B neighbors.py | diff -u neighbors.txt -
~~~

The last command is a much slower independent replication. Its progress messages go to standard error.

## 6. Sharpness for one common point

For $(a,b)=(1,2)$ take $I=[9/5,15/8]$. Its blockers are exactly $9,13$. The [four gap types](DILATIONS.md#2-the-remaining-set-and-three-universal-gaps) and their reflections exhaust the safe set. The speed 13 blocks the third type. On the fourth, speed 9 has distance at most $15/8$. On the second $[17/8,15/7]$, speed 9 has distance at most $23/7$, attained at $15/7$, where speed 13 has distance $27/7$. The optimal common distance on the whole safe set is therefore exactly $23/56$ of a lap.

## 7. Sharpness for the entire gap

Take $a=1$, $b=133+224k$ for $k\ge0$. Here $f=7$ and $17(b-a)\equiv4\pmod{32}$. Put $\theta=7/(2H)$ and $s=15/4-\theta$. At this time the orbit enters $P$ on $h=17$ and has $y=1+2\theta$.

We verify it gives a longest gap. The width bound of the main proof gives $DL>3/2$, leaving only $P,Q$ after reflection. Along their two incoming edges the least possible losses in $e$ are
$$
 \begin{array}{c|cc}
 P & f/(2H)& 3((-f)\bmod32)/(4b)\\
 Q & 3g/(4C)& ((-g)\bmod32)/(2D)
 \end{array}
 \qquad g=17(b-a)\bmod32.
$$
Indeed $bx-ay\in8\mathbb Z$ and the loss on an edge is linear in the displacement along it. For $P$ the coordinates have $(\Delta,y-y_0)=(-\theta,2\theta)$ or $(\theta/3,0)$. For $Q$ they are $(-\theta/3,\theta)$ or $(\theta,-\theta)$. Substitution gives these four bounds. A loss beyond the edge length simply provides no candidate. Here $7/(2H)$ is smallest and is attained. Hence $I=[s,s+L]$ with $L=(7/4-\theta)/E$ is longest.

The integer $w=4+16b/7$ satisfies $w>H$, $7w=8E+4$ and, for one integer $m$,
$$
       ws-8m=-1+2/H,\qquad w(s+L)-8m=1-1/E.
$$
It blocks $I$. In the forward neighbor $J$ the right end is $v=s+(11/4+\theta)/C$. At $v$ the $C$ form equals 15, and $15/4<v<19/5$ gives $y_v=15-3v$ with all the other forms still in their allowed strips. The phase of $w$ goes from $23/7+1/(7E)$ to $37/7-20/(7C)$. Thus its minimum distance over that whole neighbor in laps is
$$
                        19/56+5/(14C).
$$

The previous neighbor ends at $p=s-(2+7/H)/b$. Here $bp\equiv7\pmod8$ and $11/3<p<15/4$, so the other five forms clear by substitution. The speed $b$ forbids the intervening interval up to $s-7/(Hb)$, and $H$ forbids the last $2/H$ before $s$. These overlap since $b>7/2$. At $p$ the phase of $w$ relative to $8(m-1)$ is $7+2/H-(w/b)(2+7/H)$, positive and below $19/7$.

So this single blocker limits the better of the two immediate neighbors to at most $19/56+5/(14C)$ in ordinary laps. Letting $k$ grow proves sharpness. The [examples](examples.py) include exact checks from this sequence.

## 8. Sharpness for an endpoint

Here is one argument that bounds **all four endpoints** of the two neighbors. Use the sequence
$a=2n^2,\ b=2p n^2+2n+1$ for each fixed integer $p>2$. As $n$ grows, $b/a\to p$, the entry tends to $P$ or $Q$ after orientation, and $HL\to\lambda_p=7(4+2p)/(4(3+2p))$. The nonresonance and rectangle arguments in [the optimal-time proof](OPTIMAL.md#4-application-to-the-eleven-case-family) apply. The linear term in $b$ again forces the rational dependence in that proof to be trivial.

Now let $p$ increase and choose $n$ sufficiently large at each step that two blockers have $(w/H,ws\bmod 8)$ within $1/p$ of $(1,-1)$ and $(2/\lambda_p,-1)$ respectively, using signed phases. This follows by taking small interior rectangles near the vertices of the limiting triangle. Also take $b/a$ within $1/p$ of $p$. Pass to a subsequence with the same entry corner. Then $HL\to7/4$, $a/H\to0$ and $b/H\to1/2$.

Measure time displacement from $s$ in units $H^{-1}$. The forward neighbor's endpoints tend to $15/4,11/2$. The first follows from the jump formula, and the upper bound on the second from $M\le L$. At any fixed displacement $d$ strictly between them the limiting phase pair is $(x_0,y_0+d/2)$, inside all six strips of the forward neighbor. This gives the matching lower bound on the second endpoint.

The previous neighbor's endpoints tend to $-17/4,-4$. To see this, move backward. At $P$ the $b$ phase traverses its forbidden strip over limiting backward distances 0 to 4. At $Q$ the $C$ phase does so. In either case it starts within $o(1)$ of its lower wall and the actual wall active at $s$ forbids at least the first two units backward. Thus there is no intervening component. At backward distances $d$ strictly between $4$ and $17/4$ all six limiting phases are interior to safe strips, by substituting $(x_0,y_0-d/2)$. The $E$ phase enters a forbidden strip at $17/4$. These strict tests on either side give the asserted endpoints.

At the near forward endpoint the first blocker has limiting distance $-1+15/4=11/4$. At the far forward endpoint and the two previous endpoints the second blocker has limiting distances $19/7,15/7,17/7$, respectively, by reducing $-1+(8/7)d$ modulo 8 with signed displacement $d$. The best of all four endpoints thus has limiting distance at most $11/4$. This proves sharpness of $11/32$ in laps.
