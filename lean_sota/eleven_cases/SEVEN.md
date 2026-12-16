# The exact jump and the seven exceptions to the width criterion

Use the [main notation](README.md), with scaled time $x=8t$. In particular $D=2a+2b,\ E=3a+2b,\ H=4a+2b$. Take a positive coprime pair and any longest gap $I=[s,t]$ with **at least one integer blocker**, and put $L=t-s$.

**Theorem.** Unless $(a,b)=(1,2)$, orient $I$ by reflection so it exits at the upper wall of $E$. This orientation exists. The next gap $J$ begins exactly at
$$
                 z=t+2/E .
$$
Both $z$ and the later of $z$ and $s+30/(7H)$ belong to $J$. At $z$ every blocker has distance $>5/16$ lap, and at the latter time every blocker has distance $>23/56$ lap. Even the real speeds $w>H$ that block the oriented lift of $I$ satisfy these two bounds and have distance $>7/24$ throughout $J$. The initial nonemptiness hypothesis refers to integer blockers. For a real speed the choice of lift matters.

For $(1,2)$ orient to $[9/5,15/8]$. The jump is $2/H$, and $J=[17/8,15/7]$. Both integer blockers clear throughout it. Choose $15/7$ to obtain exactly $23/56$ lap.

**More precisely**, the two simple hypotheses
$$
                   b\ge2a,\qquad DL>3/2                        \tag{1}
$$
of the [real-speed transfer](Eleven/Transfer.lean) hold except in the seven rows below. These are all exceptions under the nonemptiness hypothesis. The intervals shown are oriented to the right. The only other longest gap in each row is its reflection.

| $(a,b)$ | Integer blockers | $I$ | $J$ |
|---|---|---|---|
| $(1,2)$ | $9,13$ | $[9/5,15/8]$ | $[17/8,15/7]$ |
| $(4,7)$ | $31$ | $[113/22,135/26]$ | $[137/26,53/10]$ |
| $(6,31)$ | $90$ | $[361/49,591/80]$ | $[593/80,639/86]$ |
| $(7,10)$ | $49$ | $[177/34,215/41]$ | $[217/41,85/16]$ |
| $(7,25)$ | $81$ | $[113/64,127/71]$ | $[129/71,11/6]$ |
| $(9,34)$ | $110$ | $[137/61,43/19]$ | $[217/95,239/104]$ |
| $(47,106)$ | $405$ | $[1121/400,991/353]$ | $[993/353,695/247]$ |

In particular, **three or more blockers force (1)**. The [stronger bounds for integer speeds](ADJACENT.md) apply to this same explicit neighbor. The [explicit rule](Adjacent.lean), the [real-speed extension](Seven/Combine.lean) and the [three-blocker criterion](Seven/Combine.lean) are all checked in Lean.

The [longer fixed shift](SIDES.md) improves the common distance outside $(1,2)$ to $>17/40$ lap at $s+22/(5H)$ in this same neighbor. This note establishes the classification and the earlier time used to derive that improvement.

## 1. The narrow range

Write $n=b-2a$ and $f=(15b-4a)\bmod32$. For $n\le-31$ the width rule excludes any blocker. For $n\ge31$ the neighbor rule proves (1). We will show that **no** exception with $|n|\le30$ has $H\ge8192$.

Suppose otherwise. Since $H=8a+2n$ we have $a>1000$, $E>7000$, $D/H<0.752$ and $n\ne0$. Write $w=H+r$ for an integer blocker and $\delta=2-wL>0$. The corner estimate gives
$$
 EL\ge7/4-f/(2H),\qquad
 4E\delta\le 2(n+f)-r(7-2f/H).
$$
For positive $n$ the failure of (1) requires $DL\le3/2$, whence $n\le D f/H<24$ by $7D-6E=2n$. The displayed inequalities give the two rows
$$
\begin{array}{c|c|c}
 n & r & \delta\\\hline
 -27\le n\le-1 & 1\le r\le8 & <31/14000\\
 1\le n\le23 & 1\le r\le15 & <54/14000 .
\end{array}                                                     \tag{2}
$$

As $HL>3/2$, the [strip-index argument](README.md#1-the-local-geometry) leaves the following three cells after reflection. Let $x=as\bmod8,\ y=bs\bmod8$ and set
$$
 x=X/4+\Delta,\quad y=Y/4+\Gamma,\quad
 h_0=X+Y/2,\quad d'=\Gamma-2\Delta,\quad h'=4\Delta+2\Gamma.
$$

| Cell | $(X,Y)$ | $\tau$ | Exit equation |
|---|---|---|---|
| $P=1112$ | $(15,4)$ | $3\Delta+2\Gamma$ | $EL=7/4-\tau$ |
| $Q=2223$ | $(17,17)$ | $3\Delta+2\Gamma$ | $EL=7/4-\tau$ |
| $R=2123$ | $(23,4)$ | $2\Delta+2\Gamma$ | $DL=3/2-\tau$ |

Here $\tau\ge0$ by the two incoming walls. The corresponding upper wall first gives $\le$ in the last column, so
$$
  \tau\le31/(2H)<27/14000\quad(P,Q),\qquad
  2E\tau\le D f/H-n<24-n\quad(R).
$$
For $P,Q$ the incoming inequalities give $-\tau\le\Delta\le\tau/3$ and $-\tau/3\le\Delta\le\tau$, respectively. For $R$, $y\ge1$ and $4x+2y\ge25$ give $-\tau/2\le\Delta\le\tau/2$. These bounds put every other lower wall strictly below its coordinate. The exit wall in the table must be reached since the other upper walls have slack. This follows by substitution using $HL<2$ and $aL<1/2$. For example in $R$ the upper wall at $x=7$ has slack because $x<5.76$ and $aL<1/2$. Thus maximality gives the three equalities and requires one of the two incoming walls at the start.

## 2. Two ways to compute the same phase

Let $ws\equiv-1+u\pmod8$, $0<u<\delta$. Then
$$
 ns\equiv(Y-2X)/4+d',\qquad
 rs\equiv-1-h_0+u-h'\pmod8 .
$$
Comparing the two expressions for $4nrs$ shows that
$$
 Z=4(B-nu),\qquad B=r d'+n h'
$$
is an integer, with
$$
       r(Y-2X)+4n(1+h_0)+Z\equiv0\pmod{32}.                   \tag{3}
$$

Define another integer $q=4(a\Gamma-b\Delta)$. Then $q\equiv Xb-Ya\pmod{32}$ because $bx-ay\in8\mathbb Z$. Here are all incoming edges. The entries in the last two columns are coefficients multiplying $\tau$.

| Edge | $(\Delta,\Gamma)$ | $q$ coefficient | $B$ coefficient |
|---|---|---:|---:|
| $P$, $h=17$ | $(-\tau,2\tau)$ | $2H$ | $4r$ |
| $P$, $y=1$ | $(\tau/3,0)$ | $-4b/3$ | $(4n-2r)/3$ |
| $Q$, $c=17$ | $(-\tau/3,\tau)$ | $4C/3$ | $(2n+5r)/3$ |
| $Q$, $d=17$ | $(\tau,-\tau)$ | $-2D$ | $2n-3r$ |
| $R$, $h=25$ | $(-\tau/2,\tau)$ | $H$ | $2r$ |
| $R$, $y=1$ | $(\tau/2,0)$ | $-2b$ | $2n-r$ |

In fact $|Z|<1$. For positive $n$, $\tau<27/14000$ in all cells and $-45\tau\le B\le60\tau$ by (2). Thus
$$
 -(45\cdot27+23\cdot54)<14000(B-nu)<60\cdot27.
$$
For negative $n$ we have $-78\tau\le B\le32\tau$ in $P,Q$ and $-62\tau\le B\le16\tau$ in $R$, where $\tau<51/14000$. Consequently
$$
 -\max(78\cdot27,62\cdot51)<14000(B-nu)<32\cdot51+27\cdot31.
$$
All bounds are strictly between $-3500$ and $3500$.

Hence $Z=0$, so $u=B/n$ and (3) gives
$$
 \begin{array}{lll}
 P,R: & r=4k,& n\equiv k\pmod4,\\
 Q:   & r=2k,& n+3k\equiv0\pmod{16}.
 \end{array}                                                    \tag{4}
$$
In both lines $k\ge1$. Next compare $4nr(as)$ with $4na(rs)$ modulo $32n$ and substitute $nu=B$. The identity $4(n\Delta-a d')=-q$ gives
$$
        n\mid r q,\qquad r q/n\equiv rX+4(1+h_0)a\pmod{32}.    \tag{5}
$$
Finally the exit equations give
$$
\begin{array}{ll}
 4E(\delta-u)=(2n-7r)(1+q/n) & (P,Q),\\
 2D(\delta-u)=(2n-3r)(1+q/n) & (R).
\end{array}                                                     \tag{6}
$$
For the first use $H\tau-Eh'=q/2$ and $n\tau-E d'=-7q/4$. For the second use $H\tau-Dh'=q$ and $n\tau-D d'=-3q/2$. Both $u$ and $\delta-u$ must be strictly positive. In particular $\tau=0$ is impossible, so $q\ne0$.

## 3. There are no possible integers

For negative $n$, (6) forces $q>|n|$. In $P,R$ the positive-$q$ row has $B>0$, impossible since $nu<0$. In $Q$ we have
$$
          0<q\le 62C/(3H)<13
$$
by $C/H=5/8-n/(4H)$. Since $k\le4$ the congruence (4) now gives $-n=3k$. But $B<0$ would require $-n>5k$. Thus $n>0$.

**Positive $q$.**

* In $P$, (6) gives $n>14k$, so (4) leaves $k=1$ and $n=17,21$. As $q\le31$ and $n\mid 4q$, we must have $q=n$. But $DL\le3/2$ gives $n\le2D\tau=Dq/H<q$.
* In $Q$, $n>7k$ leaves $(k,n)=(1,13),(3,23)$. Each contradicts $n\mid 2kq$ and $0<q<13$.
* In $R$, $n>6k$ and $q<(4/7)(24-n)$ because $E/H\ge7/8$. For $k=1$, $n\ge9$ is odd, hence $q\ge n$, impossible. For $k=2$, $n\ge14$ is twice an odd integer, and $n\mid8q$ gives $q\ge7$, impossible. For $k=3$, $n=19,23$, so $n\mid12q$ is impossible. Larger $k$ violate $n\le23$.

**Negative $q$.** In each cell $u>0$ requires respectively $n>2k,3k,2k$ in $P,Q,R$. Thus the factor $2n-7r$ or $2n-3r$ in (6) must also be checked. If it were positive, then $n>14k,7k,6k$, respectively. Such a sign is possible algebraically and requires a separate exclusion, given below.

In $P,R$ we have $n\equiv k\bmod4$ and $n>2k$, so $n\ge5$. Also $q\equiv n\bmod2$. In $P$, $|q|\le62b/(3H)<6$. In $R$, $|q|<(b/E)(24-n)<(24-n)/3$. If the first factor in (6) is negative, $|q|>n$ and parity forces $|q|\ge n+2\ge7$, impossible. If it is positive the same possible $k,n$ and divisibilities as for positive $q$ in $P,R$ apply. The lower bounds on $|q|$ in those cases contradict the displayed upper bounds.

In $Q$ we have $|q|\le31D/H<24$. When $n<7k$, we need $|q|>n$, so $n\le22$. The restrictions $3k<n<7k$ and (4) leave $(k,n)=(2,10),(4,20),(5,17)$. When $n>7k$ the possibilities from the positive-$q$ analysis are $(1,13),(3,23)$, and $|q|<n$. These last two are excluded by $n\mid2kq$. So are $(4,20),(5,17)$ since no multiple of $5$ lies strictly between $20$ and $24$ and no multiple of $17$ lies strictly between $17$ and $24$.

Only $(k,n)=(2,10)$ remains. Here $q$ is odd because $q\equiv17(b-a)\equiv a+n\bmod2$ and $a$ is coprime to 10. As $10\mid4q$ we must have $q=-15$. Then $17(a+10)\equiv-15\bmod32$ gives $a\equiv-9\bmod32$. But (5) would require
$$
                 -6\equiv 4\cdot17+106a\equiv10\pmod{32}.
$$
This contradiction completes the unbounded part.

## 4. The explicit displacement

All remaining exceptions to (1) have $H<8192$ and $|n|\le30$. Section 5 explains the Lean check. Independently, both programs for the [sharp bounds](ADJACENT.md#5-finite-complement-and-reproducibility) record all failures of (1) among the blocked longest gaps. The [output](neighbors.txt) gives exactly the seven rows at the start of this note.

When (1) holds, Section 1 of the [main proof](README.md) gives the jump $z=t+2/E$. Equation (2) there gives $>5/16$ lap at $z$ and $>7/24$ on the following gap for every real blocker. We show directly, at **every height**, that the common time $s+T_0$ with
$$
                 T_0=\max(z-s,30/(7H))
$$
is in this neighbor. Only the case $T_0>z-s$ needs checking. Write $T_0=30/(7H)$. As $b\ge2a$, we have $a/H\le1/8$, $b/H<1/2$. Also $\tau+aL<1/4$ by $DL>3/2$, so
$$
       a(T_0-L)\le H(T_0-L)/8<39/112.
$$
In $P$ the tightest upper wall is the one for $C$. Initially $c\le49/4+\tau$, and $C=H/2+a$. At the proposed time
$$
 c+CT_0 < 49/4+1/4+15/7+39/112<15 .
$$
For the other upper walls, $aT_0\le15/28$, $bT_0<15/7$, $DT_0,ET_0,HT_0\le30/7$. At entry in $P$ we have $x<4$, $y<3/2$, $d<10$, $e<27/2$, $h<18$. In $Q$, $x,y<9/2$, $c,d<18$, $e<43/2$, $h<26$. These bounds suffice on substitution, using the new $E$ strip. All coordinates have increased from $z$. This proves inclusion. Since $30/(7H)\le T_0\le20L/7$, the signed phase of every real blocker is strictly between $23/7$ and $33/7$ there.

For the six exceptional pairs other than $(1,2)$, write $J=[z,v]$ as in the table. Direct substitution verifies the same jump and the inclusion of the chosen time. The table gives $H(z-s)\ge7/2$, $z-t\le3L/2$, $v-t\le7L/3$, $30/(7H)\le T_0\le20L/7$. The strict guarantees follow from $w>H$ and $wL<2$ in the phase bounds. [Models.lean](Seven/Models.lean) proves this step even on translated lifts. For $(1,2)$ use $9,13$ directly.

## 5. The kernel check

[Jump.lean](Jump.lean) proves Section 4 under (1). In the range $H\ge8192$, [the orbit](Seven/Orbit.lean), [edges](Seven/Edges.lean), [cells](Seven/Cells.lean) and [bounds](Seven/Bounds.lean) give all the inputs to [the integer elimination](Seven.lean). That calculation leaves only the triples $(n,r,q)=(10,4,-20),(10,4,-15)$ before applying parity and the final congruence. [Long.lean](Seven/Long.lean) concludes (1) for every blocked longest gap in that range.

The bounded proof [Classify.lean](Seven/Classify.lean) needs at most the 61 values $-30\le n\le30$ for each $1\le a\le1031$ with $H<8192$. The corner estimate already settles cases where $(H+1)L_0\ge2$ or the neighbor rule applies. Below $H=256$ the check can afford to test all lower contacts. For $256\le H<8192$, a further observation reduces the search to **six contacts per pair**.

Indeed $EL>1.68,\ DL>1.35,\ HL<2$ suffice for the three cells and six edges above. The first inequality follows from the corner estimate. For the second note that
$$
       2E(3/2-DL)\le31D/H-n\le 213/4 .
$$
Use $D/H\le3/4$ for $n\le0$ and $D/H<1$ otherwise. As $8E=7H+2n$ and $H\ge256$, also $H(3/2-DL)<32$. In $P,Q$ we have $2H\tau\le31$. Thus $|q|<32$ on every incoming edge, and the sign of $q$ is specified by that edge. There is just one possible integer $q$ in the indicated half-open interval $[0,32)$ or $(-32,0]$ congruent to $Xb-Ya\bmod32$.

Write $as=8i+x,\ bs=8j+y$, $K=bi-aj=(q-Xb+Ya)/32$. If $Ua+Vb=1$, then for a contact of the form $ua+vb$ we have
$$
                 ui+vj\equiv(uV-vU)K\pmod{ua+vb}.
$$
This follows by expanding $(ua+vb)(Ui+Vj)$. It identifies the contact time modulo 8 from the incoming wall. [Probes.lean](Seven/Probes.lean) and [Cover.lean](Seven/Cover.lean) prove that these six possibilities suffice, allowing reflection.

[Finite.lean](Seven/Finite.lean) uses the six contacts to propose a lower bound $m/d$ on the longest length. It checks a concrete safe interval for that bound. For each $H<w<2d/m$ it suffices to check that no possible start supports $m/d$ with the slower runners safe and the faster runner blocking. [Sound.lean](Seven/Sound.lean) proves this inference and [Batches.lean](Seven/Batches.lean) performs the arithmetic by kernel reduction. The seven exceptional pairs are handled separately. [Small.lean](Seven/Small.lean) and [Rows.lean](Seven/Rows.lean) check their longest gaps up to translation and reflection, both endpoints of the neighbor and the complete integer blocker lists.

Finally [Combine.lean](Seven/Combine.lean) joins the ranges and [Adjacent.lean](Adjacent.lean) returns to ordinary time. There are no external data dependencies in this proof.
