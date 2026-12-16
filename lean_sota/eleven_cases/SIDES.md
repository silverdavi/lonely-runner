# How much does the choice of side buy?

The target for the slower runners is $1/8$ lap. We keep the [same family and definition of a blocker](README.md). Only pairs with at least one integer blocker of a longest gap enter the statements below. Orient the longest gap to exit at $E$ as in [the seven-case proof](SEVEN.md), excluding $(1,2)$.

**Fixed time, all heights.** In ordinary time write $I=[s,t]$. The immediately following gap contains
$$
                    p=s+\frac{11}{20H}.
$$
Every blocker has distance **strictly greater than $17/40$ lap** there. The same holds for every real blocker on this oriented lift. This is [proved in Lean](Further.lean) as `Eleven.fixed_shift` in ordinary units and `Eleven.Further.uniform` for real speeds in scaled units.

The constant is best possible even if we optimize over the entire following gap, even with arbitrarily many blockers.

**Free choice of side, asymptotically.** Let $M$ be the best common blocker distance in laps at a single time in **either** of the immediately adjacent gaps. Put
$$
 \begin{aligned}
  128r_*^3+12r_*^2-132r_*+13&=0,\qquad 0.100<r_*<0.101,\\
  R_*&=\frac{11}{2+4r_*}-1.
 \end{aligned}
$$
Over blocked coprime pairs going to infinity,
$$
            \liminf M=\frac{R_*}{8}=0.44755239180473\ldots .
$$
The same liminf holds if the number of blockers is required to tend to infinity. This is a limiting statement, with no claim of an exact inequality at each finite height. The argument for sharpness and the two-sided limit below is mathematical, separate from the formal fixed-time proof.

## 1. The constant displacement

For the proofs switch to **scaled** time, multiplying ordinary time and distances by eight. Write $I=[s,t]$, $L=t-s$, $\lambda=HL$, $D=2a+2b$, $E=3a+2b$, $H=4a+2b$. The proposed shift is $q=22/(5H)$. The key width bound is
$$
                           \lambda\ge11/7.                     \tag{1}
$$

First consider the standard case $b\ge2a,\ DL>3/2$. For $H\le44a$, $D\le21H/22$ implies (1). With $f=(15b-4a)\bmod32$, the [corner bound](README.md#2-one-orbit-point-gives-a-lower-bound) gives $\lambda\ge(7H-2f)/(4E)$ whenever the numerator is nonnegative. This suffices if $5H+44a\ge14f$. Failure of both tests forces $44a<H$ and $5H+44a<434$, so $a=1,\ 21\le b\le36$. Using the actual residues leaves only the three rows below. Substitution gives safe intervals of sufficient width.

| $b$ | Scaled interval for $(1,b)$ | $H$ times its length |
|---:|---|---:|
| 21 | $[193/44,199/45]$ | $1633/990$ |
| 30 | $[265/63,127/30]$ | $544/315$ |
| 32 | $[281/67,135/32]$ | $901/536$ |

The gap after $I$ begins at $z=t+2/E$. We have $E L\le7/4$ and $E/H\ge7/8$, so $H(z-s)\le30/7<22/5$. It remains to stay in that gap until $s+q$. In the notation of the [local geometry](README.md#1-the-local-geometry), write $\tau=7/4-EL$ and $x=as\bmod8,\ y=bs\bmod8$. At corner $P$ we have $3x+y\le49/4+\tau$. The tight upper bound is the one for $C=H/2+a$. The extra room needed follows from
$$
 a(q-L)< a\left(\frac{22}{5H}-\frac{3}{2D}\right)\le\frac3{10}.
$$
Indeed the second inequality after multiplication by $10HD$ is $(H-8a)(3H-11a)\ge0$. Since $\tau+aL<1/4$,
$$
  3x+y+Cq
   \le49/4+\tau+11/5+aq
   <49/4+1/4+11/5+3/10=15 .
$$

For clarity the other inequalities follow from $aq\le11/20,\ bq<11/5,\ Cq\le11/4$ and $Dq,Eq,Hq\le22/5$. At $P$, $x<4,\ y<3/2,\ 2x+2y<10,\ 3x+2y<27/2,\ 4x+2y<18$. At $Q$, $x,y<9/2,\ 3x+y,2x+2y<18,\ 3x+2y<43/2,\ 4x+2y<26$. Use the new upper wall for $E$. All coordinates increase from $z$, giving inclusion of the entire segment $[z,s+q]$.

The six [exceptional rows](SEVEN.md) besides $(1,2)$ satisfy (1) and $z\le s+q\le\max J$ directly from their table. This completes the geometric step.

Now take **any real** blocker of the chosen lift. There is an integer $m$ with $ws-8m>-1$, $wt-8m<1$ and $wL<2$. Since $w>H$ and (1) gives $q\le14L/5$, we have
$$
   \frac{17}5=-1+\frac{22}5
   <w(s+q)-8m<1+w(q-L)<1+18/5=\frac{23}5 .
$$
Dividing by eight proves the fixed-time statement. The only pair excluded, $(1,2)$, has the smaller global optimum $23/56$ as shown in [the sharpness proof](ADJACENT.md).

## 2. Why the forward guarantee is sharp

Use integers $m\equiv13\bmod32$, $m>0$, and put
$$
 n=1024m^3+1,\quad a=mn+(n-1)/32,\quad b=2a+n,\quad K=64m+18.
$$
These are primitive since $32a\equiv-1\bmod n$. Here $8H=nK-2$ and $f=1$. The corner segment with
$$
 s=\frac32+\frac{K}{H},\qquad
 (x,y)=\left(\frac{15}4-\frac1{2H},1+\frac1H\right),\qquad
 L=\frac{7/4-1/(2H)}{E}
$$
lies on the orbit. Indeed $ns\equiv3/2+2/H\bmod8$ and
$as=3a/2+K/8-2-1/(2H)$, with $a\equiv13\bmod32$. It satisfies $DL>3/2$ by $Hn>D$.

To see maximal width, any longer crossing would have to come from one of the [four edges](TIES.md). Its loss $\tau$ satisfies $0\le\tau<1/(2H)$. Its integer $q$ from that table would have $|q|\le2H\tau<1$. Both corner residues are nonzero, since the $P$ residue is 1 and at $Q$ we have $17(b-a)\equiv17(13+1)\not\equiv0\bmod32$. This is impossible.

Every $w=H+r$ with $1\le r\le m^2$ and $r\equiv4\bmod16$ blocks this gap. Its signed phase at the start is $-1+rK/H$ since $Hs\equiv1\bmod8$. We need
$$
  0<rK/H<2-(H+r)L=\frac{2(n+1)-r(7-2/H)}{4E}.
$$
This follows from $4rK+7r<2n$ and $E<H$. In particular the number of blockers tends to infinity.

Track just $w=H+4$. We have $a/H\to1/8$, and its starting phase tends to $-1$. For any time in the following gap put $d=H(y'-s)$, where $y'$ denotes this time. The upper $C$ wall imposes
$$
        d\le \frac{15-(3x+y)}{C/H}=\frac{22}5+o(1).
$$
Indeed $C$ remains in the same strip at $z$ and cannot change strips in the connected gap. The chosen blocker's phase at $y'$ is positive and at most $17/5+o(1)$. Its distance alone bounds the best possible common clearance. Together with Section 1 this proves sharpness for the forward neighbor.

## 3. Choosing the better side

Take any sequence of blocked instances with $H\to\infty$. Pass to a subsequence so the starting corner is fixed as $P$ or $Q$ and $a/H\to r$. By [the width classification](SEVEN.md), $0\le r\le1/8$, and $EL=7/4+O(1/H)$ by the corner estimate and the upper wall. Thus
$$
 \lambda\to\ell(r)=\frac{7}{4(1-r)},\qquad
 \frac1H(a,b,C,D,E,H)\longrightarrow
    (r,\tfrac12-2r,\tfrac12+r,1-2r,1-r,1).
$$
In the limit the starting phases, unwrapped as in the local proof, are

| Corner | $x$ | $y$ | $c$ | $d$ | $e$ | $h$ |
|---|---:|---:|---:|---:|---:|---:|
| $P$ | $15/4$ | $1$ | $49/4$ | $19/2$ | $53/4$ | $17$ |
| $Q$ | $17/4$ | $17/4$ | $17$ | $17$ | $85/4$ | $51/2$ |

In this section use $u$ for forward displacement multiplied by $H$, and $T$ for backward displacement multiplied by $H$. The bounds on the signed blocker phases at those respective times are
$$
       u-1< w(s+u/H)-8m < 2u/\lambda-1\quad (u>\lambda),      \tag{2}
$$
$$
       -1-2T/\lambda< w(s-T/H)-8m < 1-\lambda-T\quad (T>0).    \tag{3}
$$
They follow from $H<w<2/L$ and the two endpoint inequalities. These hold simultaneously, independent of the size of the list.

Define
$$
   F(r)=\frac{11}{2+4r}-1,\qquad
   B(r)=\ell(r)+\frac{17}{2(1-2r)}-9 .
$$
The decreasing $F$ and increasing $B$ meet once, at $r_*$ in the statement, as one sees by clearing denominators and checking the signs at $0.100$ and $0.101$. Thus $F(r_*)=B(r_*)=R_*$. Put
$$
     u_*=1+R_*,\qquad T_*=\frac{17}{2(1-2r_*)}.
$$

**Forward choice.** For $Q$ at every $r$, and $P$ when $r\le r_*$, we can take $u=u_*+o(1)$ in the forward neighbor. Indeed its start tends to $15/(4(1-r))\le30/7<u_*$. For the end use the phase table and the limiting velocities. At $P$ the $C$ upper wall permits
$$
                  u\le \frac{15-49/4}{1/2+r}=F(r)+1.
$$
At $u_*$ all other upper walls have strict slack, using the new $E$ strip. At $Q$ all upper walls have strict slack, including $17+(1-2r)u_*<23$ and $51/2+u_*<31$. At a limiting equality take the lesser of $u_*$ and the actual displacement of the far endpoint. Linear motion in the strips then gives the claimed time. By (2) the common distance is at least $R_*-o(1)$ in scaled units, since $2u_*/(7/4)-1<8-R_*$.

**Backward choice.** At $P$ when $r_*\le r\le1/8$, the preceding gap, in the variable $T$, has endpoints tending to
$$
                        10,\qquad T_D(r)=\frac{17}{2(1-2r)}.
$$
Here are details that also rule out intervening singleton gaps. In the limit the following **open** forbidden intervals overlap successively.

| Speed | Forbidden $T$ interval |
|---|---|
| $H$ | $(0,2)$ |
| $b$ | $(0,2/(1/2-2r))$ |
| $C$ | $((49/4-9)/(1/2+r),(49/4-7)/(1/2+r))$ |
| $H$ | $(8,10)$ |

For instance the upper end of the $b$ interval is at least $20/3$, the lower end of the $C$ interval is at most $65/12$, and its upper end is at least $42/5$. The overlaps are strict and persist at finite height. At least one of $H,b$ is an incoming wall at $P$, so the coverage starts immediately at $T=0$. The next upper $H$ wall is at $10+o(1)$ and the lower $D$ wall is at $T_D(r)+o(1)$. Between them the six coordinates belong to
$$
             [1,7],\ [-7,-1],\ [1,7],\ [1,7],\ [1,7],\ [1,7]
$$
respectively. To verify this, $10\le T\le34/3$ and $1/10\le r\le1/8$ give strict slack for $a,b,C,E$ by substitution in the table. The $D$ coordinate decreases from at most 2 to 1 while $H$ decreases from 7 to at least $17/3$. Only the specified walls are tight, and $T_D(r)>10$. Thus these are the actual neighboring endpoints for large inputs.

Take $T=T_*+o(1)$, clipping to the far endpoint if needed. By (3) all signed phases are between $-16+R_*-o(1)$ and $-8-R_*+o(1)$. Indeed $1-\ell(r_*)-T_*=-8-R_*$, and $-1-2T_*/\ell(r_*)>-12$ follows already from $0.100<r_*<0.101$. The limit lower bound follows for the other side as well. Taking subsequences establishes the full liminf lower bound.

## 4. Sharpness even with both sides available

Let $a=2^k$ with $k\ge5$, and take $b$ to be the largest integer congruent to $15\bmod32$ below $(1/(2r_*)-2)a$. These are coprime, $a/H\to r_*$ and $b/a$ tends to an irrational number. Indeed the polynomial defining $r_*$ has no root modulo 5 and its leading coefficient is prime to 5, so there can be no rational root.

Here $15b-4a\equiv1$ and $17(b-a)\equiv-1\bmod32$. The same integer-loss argument as in Section 2 shows the $P_H$ segment with $\tau=1/(2H)$ is longest for all sufficiently large $k$. It satisfies the width condition since $b/a\to 2.98098\ldots>2$. The following and preceding gaps therefore have upper displacement limits $u_*$ and $T_*$ respectively, by the two active walls just calculated.

To bound what **any** choice in either gap can achieve, use the [rectangle argument](OPTIMAL.md#3-a-general-upper-bound-when-the-phases-are-spread-out). It applies here since $H|js|_8\to\infty$ for each fixed nonzero integer $j$, where $|x|_8$ denotes distance to $8\mathbb Z$. Otherwise on a subsequence $\epsilon=js-8m=O(1/H)$. The phases at $P$ show that $a\epsilon,b\epsilon$ are fixed rationals $p,q$ up to $O(1/H)$ after another subsequence. Then $bp-aq=O(1)$. Irrationality of the limiting ratio implies $p=q=0$. Consequently $(8am/j,8bm/j)$ modulo 8 converges to the corner $P$ and has fixed denominator, so eventually equals it. This contradicts the nonzero determinant residue $15b-4a\bmod32$.

Write the initial signed blocker phase as $\xi=ws-8m_w$. The rectangle argument supplies blockers approaching each of the two vertices
$$
  (w/H,\xi)\longrightarrow(1,-1)
          \quad\hbox{and}\quad(1,1-\ell(r_*)).
$$
Indeed each fixed interior rectangle close to a vertex receives a positive limiting number of blockers per unit height. In particular the lists grow without bound. The first blocker bounds the distance anywhere forward by $u_*-1+o(1)$. Its signed phase is positive and no greater than that quantity. The second bounds the distance anywhere backward by $\ell(r_*)+T_*-9+o(1)$, by taking distance to $-8$ in (3) with the actual phase $\xi-(w/H)T$ below $-8$. The errors are uniform since both displacements are bounded. The bounds agree at $R_*$, as required.

The [calculation](sides.py) checks the two families using exact fractions. The [displayed results](sides.txt) truncate decimals to twelve places. The limit proof does not use the numerical output.

~~~sh
python3 -B sides.py | diff -u sides.txt -
~~~
