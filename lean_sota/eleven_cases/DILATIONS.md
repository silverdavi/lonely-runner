# Exactly when a common divisor breaks two gaps

This is an extension of the [coprime theorem](README.md). It uses separate exact finite checks. Keep the same six forms and target $1/8$, but now let $a,b$ be **any** positive integers.

**Classification.**

* A longest gap and at most one more gap suffice exactly when we are outside the set
  $$b=2a,\qquad 6630\mid a.$$
* If we can choose any two gaps, the exceptional set shrinks to
  $$b=2a,\qquad 218790\mid a.$$
* Three gaps always suffice, including a longest one.

In each exception, a speed attacking a pair can depend on the pair. These are counterexamples to two-gap statements. They do not give a counterexample to the lonely runner conjecture. All gaps in these examples have positive length.

## 1. Why only one ratio remains

Write $(a,b)=d(a_0,b_0)$ with $\gcd(a_0,b_0)=1$. We use scaled time, eight units to a lap. For each gap $[s,t]$ of the reduced core the lifts are
$$
             [(s+8k)/d,(t+8k)/d],\qquad 0\le k<d.
$$
They have equal length $(t-s)/d$. At a lift with $k=0$, testing an integer speed $w>dH_0$ amounts to testing the **real** speed $v=w/d>H_0$ on the original gap.

All three analytic rules for the primitive problem work for every real blocker. In the reflected case one uses a reflected time on the real line and then divides by $d$. For the 338 finite exceptions to those rules, take a longest gap $[s,t]$ in $[0,8]$. The possible real blockers form exactly the union of
$$
       \left( \max\{H_0,(8m-1)/s\},\
              \min\{2/(t-s),(8m+1)/t\}\right),\qquad m\ge0,
$$
discarding empty intervals. To test a proposed endpoint $z$ against an interval $(l,r)$ it suffices to fit $[lz,rz]$ inside one closed safe strip.

For 337 pairs there is a choice of a longest gap and a single endpoint passing this test for all intervals. In 235 cases the real blocker list for the chosen lift is nonempty. [dilations.py](dilations.py) performs this check with rational intervals. [check_dilations.cpp](check_dilations.cpp) independently enumerates contacts and tests for intersection of open bad intervals. This leaves only $(a_0,b_0)=(1,2)$.

## 2. The remaining set and three universal gaps

For $S_0=\{1,2,5,6,7,8\}$, direct intersection gives the following four gaps and their reflections $x\mapsto8-x$.

| Name | Scaled gap | Length |
|---|---|---:|
| $A$ | $[9/5,15/8]$ | $3/40$ |
| $B$ | $[17/8,15/7]$ | $1/56$ |
| $C$ | $[17/7,5/2]$ | $1/14$ |
| $D$ | $[17/6,23/8]$ | $1/24$ |

Here the four letters name gaps. Only $A$ and its reflection are longest. Denote the lifts by subscripts, for example $A_k=(A+8k)/d$. An integer blocker is unchanged under reflection of either gap separately. It suffices to consider these four types and all the indices $k\bmod d$.

For every $d$, the three gaps $A_0,B_0,C_0$ work. The only effective speeds $v=w/d>8$ that block both $A$ and $B$ belong to $(235/9,392/15)$, by the open-interval formula of Section 1. The point $5/2$ at the end of $C$ clears this entire interval.

## 3. When a longest gap plus one more suffices

**Odd $d$.** Choose $4k+1=md$. Consider $A_k,D_k$. With $z=mw\bmod4$ the phases on these lifted gaps, up to multiples of 8, are the intervals
$$
 2z+v[-1/5,-1/8],\qquad 2z+v[5/6,7/8],\qquad v=w/d.
$$
An $A$ blocker needs $8<v<80/3$. This forces either $z=1,\ 8<v<15$ or $z=2,\ 24<v<25$. In the first case the right phase on $D$ exceeds 9 and the left phase stays below 15. In the second case the right phase exceeds 25 and the left stays below 31. Thus the $D$ interval always meets a safe strip.

**One of $3,5,13,17$ missing from $d$.** We use $A_k,B_k$ at the same lift. If both were blocked, write $v=24+h/d$. We first show $0<h/d<8/3$ and
$$
 0<\left\{\frac12-h\alpha\right\}<
 \min\left\{\frac{h}{32d},\frac{8d-3h}{320d}\right\},
 \qquad \alpha=\frac{64k+15}{64d}.                         \tag{1}
$$
Here braces denote fractional part. At the end of $A$ let the phase be $8m+1-\epsilon$. By blocking, $0<\epsilon<2-3v/40$. The phase advances by $v/4$ to the start of $B$. As $8<v<80/3$, this start must land in the very next bad strip. Its phase must exceed $8m+7$, so $0<\epsilon<v/4-6$ and $v>24$. Dividing the first contact by 8 gives
$\epsilon/8=\{1/2-h\alpha\}$, since $24(15/8+8k)\equiv5\pmod8$. These are (1).

Choose a row corresponding to a missing factor.

| Missing | $q$ | $r$ | $c=15q-64r$ |
|---:|---:|---:|---:|
| 3 | 9 | 2 | 7 |
| 5 | 5 | 1 | 11 |
| 13 | 13 | 3 | 3 |
| 17 | 17 | 4 | $-1$ |

Solve $qk+r=jd$, possible since $\gcd(q,d)=1$. Then
$\alpha=j/q+c/(64dq)$. Put $x=h/d$ and $\zeta=\{1/2-h\alpha\}$. The quantity
$$
                 q\zeta+cx/64
$$
is a half-integer with odd numerator. Yet (1) puts it strictly between $-1/2$ and $1/2$. For the lower bound use $c\ge-12$. For the upper bound the piecewise linear majorant
$q\min(x/32,(8-3x)/320)+cx/64$ has values $0,(2q+c)/104,c/24$ at $0,8/13,8/3$ respectively. Each is at most $1/2$. This is a contradiction.

Together these constructions cover every $d$ with $6630=2\cdot3\cdot5\cdot13\cdot17\nmid d$.

## 4. When two shorter gaps suffice

Assume $6630\mid d$ but $218790=6630\cdot3\cdot11\nmid d$. Use $C_k,D_l$. We give the shifts as congruences, always reduced modulo $d$.

* If $9\nmid d$, write $d=3d'$ and take $r d'\equiv1\pmod3$. Set $k=(rd-3)/9,\ l=(7rd-3)/9$, $q=9$, $z=rw\bmod9$.
* If $11\nmid d$, take $rd\equiv1\pmod{11}$. Set $k=(3rd-3)/11,\ l=(4rd-4)/11$, $q=11$, $z=rw\bmod11$.

In the first case the phase intervals are $8z/9+v(C-8/3)$ and $56z/9+v(D-8/3)$. In the second they are $24z/11+v(C-24/11)$ and $32z/11+v(D-32/11)$. Test each against the open strips $(8m-1,8m+1)$. It is enough to test $8<v<28$, by the length of $C$. Only the following residues allow each individual gap to have any blocker in this range. The last two columns are disjoint in every row.

| $q$ | $z$ | $C$ blocking speeds $v$ | $D$ blocking speeds $v$ |
|---:|---:|---|---|
| 9 | 2 | $(8,35/3)$ | $(46/3,328/15)$ |
| 9 | 3 | $(10,77/5)$ | $(26,28)$ |
| 9 | 5 | $(62/3,343/15)$ | $(8,136/15)$ |
| 9 | 6 | $(26,133/5)$ | $(10,88/5)$ |
| 11 | 6 | $(8,86/7)$ | $(40/3,28)$ |

## 5. Why the two exceptional multiples really fail

The observation that makes this computation small is **projection to divisors**. If $f\mid d$, any common blocker of $X_{k\bmod f},Y_{l\bmod f}$ at scale $f$ gives a common blocker of $X_k,Y_l$ at scale $d$. Just multiply its speed by $d/f$. The change of each shift by a multiple of $f$ contributes a multiple of 8 to the corresponding phase.

For each small factor $f$ below, retain pairs of indices $(k,l)$ modulo $f$ only if no common blocker $8f<w<80f/3$ exists. Using only this speed range suffices to prove failure even for two shorter gaps. For a gap $[p/q,r/s]$ the test at $k$ is exactly
$$
 m,R=\operatorname{divmod}\big(w(p+8qk)+fq,\,8fq\big),
 \qquad R>0,\qquad w(r+8sk)<(8m+1)fs .
$$
The pair survives only if the two finite lists are disjoint. Combine the successive constraints on the two residues modulo the running least common multiple, keeping every compatible pair. Here are all the nonzero columns after the first test.

| New factor | Running modulus | $A,B$ survivors | $C,D$ survivors |
|---:|---:|---:|---:|
| 78 | 78 | 6 | 10 |
| 85 | 6,630 | 48 | 60 |
| 102 | 6,630 | 1 | 11 |
| 130 | 6,630 | 0 | 7 |
| 90 | 19,890 | 0 | 1 |
| 110 | 218,790 | 0 | 0 |

For example the first factor forces $k=l$ modulo 78 in the $A,B$ column with $k$ in $\{6,31,37,64,67,70\}$. The second forces equality modulo 85 with $k$ in $\{14,18,20,32,39,47,50,62\}$. After the third only $(4374,4374)$ remains modulo 6630, and the fourth excludes it. At the fifth stage the only surviving $C,D$ pair is $(12657,3616)$ modulo 19890.

Thus every pair involving a longest gap fails at scale 6630 and every pair fails at scale 218790. Projection extends the failures to every multiple. Sections 3 and 4 show the thresholds are exact. In particular a common divisor can matter even with no isolated times at all.

## Reproduction

[The Python program](dilations.py) builds exact blocker sets and combines compatible residues. [A separate C++ check](check_dilations.cpp) constructs actual blocking speeds at full scale for every pair surviving the first reduction. It tests 43,350 full-scale pairs for the longest-gap obstruction and 125,888,400 for the unrestricted one.

~~~sh
python3 -B dilations.py | diff -u dilations.txt -
mkdir -p .build
c++ -std=c++17 -O3 check_dilations.cpp -o .build/check_dilations
.build/check_dilations
~~~
