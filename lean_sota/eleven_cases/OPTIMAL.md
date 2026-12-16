# Moving the whole blocker list close to half a lap

We use [scaled time](README.md), so $|x|_8=\min_{j\in\mathbb Z}|x-8j|$ is measured in eighths of a lap. Let $I=[s,s+L]$ be a longest gap, $H$ the largest slower speed, $W$ its integer blockers and $\lambda=HL$. The question in this note is how large one can make
$$
                   \min_{w\in W}|wy|_8
$$
by choosing **one** time $y$ clearing all slower runners. The times $y$ and $8-y$ are equivalent.

## 1. A formula using only the starting time and width

Suppose $0<\lambda<2$. For $d>\lambda$ move from $s$ to $y=s+d/H$. Every blocker satisfies
$$
 -1+\frac{wd}{H}<wy-8m<1+\frac{w(d-\lambda)}H
$$
for the integer $m$ belonging to that blocker. Since $1<w/H<2/\lambda$, the whole list has phases between $d-1$ and $2d/\lambda-1$. Center these two bounds at 4 by taking
$$
     d=\frac{10\lambda}{2+\lambda},\qquad
     R(\lambda)=d-1=\frac{9\lambda-2}{2+\lambda}.              \tag{1}
$$
This gives a common distance strictly above $R(\lambda)/8$ laps, provided $y$ clears the slower speeds. The width alone cannot certify that last condition. We check it below for the family with many blockers.

## 2. Exact global optimum for 49,704 blockers

Take $a=2{,}000{,}000$, $b=20{,}002{,}001$. The following table uses **ordinary laps and ordinary time**.

| Quantity | Exact value |
|---|---|
| $H$ | $48{,}004{,}002$ |
| Longest gap used | $[162506009/208016008,\ 287513519/368032016]$ |
| Immediately following gap | $[287513521/368032016,\ 100004341/128010672]$ |
| Smallest distance of any blocker anywhere on that neighbor | $33551563/92008004$ |
| Best time in that neighbor | $78575987/100581283$ |
| Best minimum distance on the whole circle subject to the slower speeds | $47485943/100581283\approx0.4721151052$ |
| Two blockers attaining that minimum | $48{,}056{,}028$ and $52{,}525{,}255$ |

The only other optimum is the reflection $22005296/100581283$. The [exact verification](examples.py) computes the four possible best crossings from the edge formulas in [the adjacent-gap proof](ADJACENT.md#7-sharpness-for-the-entire-gap). The largest length satisfies $DL>3/2$, which excludes the other cells. Scanning $H<w<2/L$ with the strict phase test gives exactly 49,704 blockers. All clear at the displayed best time with the stated minimum. The two active speeds approach the closest integer from opposite directions.

**A short upper certificate.** Return to scaled units, set $R=379887544/100581283$ and suppose a time gives distance at least $R$ to every blocker. For any pair of blockers $w,w'$ we must have
$$
                       |(w-w')y|_8\le8-2R.                    \tag{2}
$$
Indeed their phases both lie in $[R,8-R]$ modulo 8. The smallest blocker is $w_0=48004337$. Add each of
$$
           32,\ 192,\ 1161,\ 6975,\ 42010,\ 252156,\ 1512968,\ 4535933
$$
to $w_0$ to get eight further blockers. Start with $[0,8]$ and intersect with (2) for these eight differences. Only 20 closed intervals remain. Intersect with the six slower speeds' safe strips in the order $a,b,C,D,E,H$, then the two active blockers' strips at level $R$. The successive counts are
$$
                  16,\ 20,\ 20,\ 30,\ 28,\ 26,\ 2,\ 2 .
$$
The last two components are exactly the proposed time and its reflection, each a singleton. This proves optimality over the full safe set with just eleven members of $W$ in the upper certificate. Full-list verification is used for the lower bound.

### A second proof of the count and optimum in Lean

[Example.lean](Example.lean) proves the longest-gap assertion, an exact characterization of the blocker set, its cardinality, both optimal times and the global upper bound. The verification uses a separate route for the expensive parts.

* [Longest](Example/Longest.lean) places the orbit determinant of any hypothetically longer crossing strictly between consecutive multiples of 8.
* [Count](Example/Count.lean) uses $48{,}004{,}003\le w\le52{,}576{,}003$. For each such $w$ let $A_w$ be the largest integer $m$ with $8m<ws+1$, and $B_w$ the smallest with $8m>wt-1$, using scaled endpoints. The contribution of $w$ is $A_w+1-B_w\in\{0,1\}$. The two sums are $179622460447029$ and $179622464969326$. Adding $4572001$ to the first and subtracting the second gives $49704$.
* [Floors](Example/Floors.lean) proves a general Euclidean algorithm for $\sum_{i=0}^{n-1}\lfloor(ai+b)/m\rfloor$. Remove multiples of $m$ from $a,b$, obtaining $r,s$. If $r>0$, put $rn+s=my+z$ with $0\le z<m$. The remaining sum equals $\sum_{j=0}^{y-1}\lfloor(mj+z)/r\rfloor$. This follows by counting the same integer pairs by rows and columns. Each descent reduces the denominator.
* [Clearance](Example/Clearance.lean) uses the same algorithm on three short ranges of speeds. Two ordered lists of integer bounds having equal sums must agree term by term. This rules out every violation of the proposed clearance without iterating over millions of speeds.
* [Sieve](Example/Sieve.lean) proves the rational interval elimination used in the upper certificate and checks the final two singleton intervals. [Optimum](Example/Optimum.lean) verifies all the input constraints and converts the result to ordinary laps.

The independent checker reads the proof terms for this example and the family theorem together. See the [replay commands](README.md#checks-and-data).

## 3. A general upper bound when the phases are spread out

Here is a way to prove that the displacement in (1) is asymptotically optimal. It explains why the same point works even when no bounded list of arithmetic progressions describes the blockers.

**Theorem.** Consider any sequence of slower integer speed sets at target $1/8$. Take gaps $[s,s+L]$ along the sequence, with $H\to\infty$, $HL\to\lambda\in[1,2)$ and
$$
                H|j s|_8\longrightarrow\infty
                   \quad\text{for each fixed integer } j\ne0.    \tag{3}
$$
Suppose some slower speed $v$ has $\limsup v/H<1/6$. Then
$$
   \limsup\ \max_{y\ {\rm safe}}\ \min_{w\in W}|wy|_8
                       \ \le\ R(\lambda).
$$
If the time $s+d/H$ from (1), using the actual $HL$ each time, is eventually safe, the limit exists and equals $R(\lambda)$. Moreover, up to reflection and an error $o(1/H)$, every asymptotically optimal safe time must be one of
$$
           s+\frac{d}{H},\qquad s+\frac{\lambda-d}{H},
               \qquad d=\frac{10\lambda}{2+\lambda}.            \tag{4}
$$
The second candidate may be ruled out by the slower runners.

**Proof.** Write $u=w/H$ and take $x=ws\bmod8$ in $[-4,4)$. The blockers fill the limiting triangle
$$
              1<u<2/\lambda,\qquad -1<x<1-\lambda u.           \tag{5}
$$
More precisely, for any fixed rectangle strictly inside this triangle, its number of points divided by $H$ tends to its area divided by 8. For each nonzero fixed integer $j$, a geometric sum of $\exp(2\pi i jws/8)$ over any speed interval is bounded by a constant times $1/|js|_8$. By (3) it is $o(H)$. Trigonometric approximation of continuous periodic functions and upper and lower approximation of an interval by continuous functions give the rectangle assertion. One explicit approximation is convolution with $M^{-1}|\sum_{j=0}^{M-1}\exp(2\pi i jx/8)|^2$ using normalized measure on the circle. Its mass is one and its mass outside every fixed neighborhood of zero tends to zero. The triangle follows from the strict blocking inequalities and $HL\to\lambda$. In particular there are eventually blockers.

**Why a successful time must track the first gap.** Pass to a subsequence with safe times $y$ whose common minimum tends to $R>2$. Lower values cannot violate the asserted bound. The real part of $\exp(2\pi i wy/8)$ is bounded above by a fixed negative constant for every blocker. Fix a rectangle inside (5). On its phase interval take a continuous nonnegative periodic bump $f$ of positive integral supported strictly inside that interval. Sum over the speed interval of the rectangle. The magnitude of
$$
        H^{-1}\sum_w f(ws)\exp(2\pi i wy/8)
$$
stays bounded away from zero, by the negative real part and the rectangle estimate. Uniformly approximate $f$ by a fixed trigonometric polynomial to sufficiently small error. One of its finitely many harmonics must then give a geometric sum of order $H$ along a further subsequence. Thus for some fixed integer $k$,
$$
                 y\equiv k s+d_H/H\pmod8,\qquad d_H\to c
$$
after taking a subsequence. This uses the same geometric-sum bound as before. Reflect $y$ if necessary to arrange $k\ge0$.

The affine form $kx+cu$ maps the **closed** triangle (5) into a single interval $[8m+R,8m+8-R]$. To see this, approximate any interior point by blockers using the rectangle property, pass to the closure, then use connectedness. The three vertex values are
$$
                c-k,\qquad c+k(1-\lambda),\qquad 2c/\lambda-k.
$$
When $m\ge0$, bound the first from below and the last from above. When $m=-j-1<0$, bound the second from above and the last from below. In both cases the result is
$$
       (2+\lambda)R\le8\lambda-(2-\lambda)(8j+k),              \tag{6}
$$
where $j=m$ in the first case and $j=-m-1$ in the second. The only case with $8j+k=0$ would give $k=0$ and $|c|\le8-R<6$. That contradicts the safety of the slower speed $v$ in the hypothesis, since $|vy|_8\le(v/H)|d_H|<1$ eventually.

Hence (6) gives $R\le R(\lambda)$. The lower bound follows from (1) when the indicated time is safe. Equality forces $k=1$, $j=0$ and both vertex bounds to be equalities. Solving for $c$ gives $d$ or $\lambda-d$. The subsequence argument also proves (4), since any failure at scale $1/H$ would persist along a subsequence. $\square$

## 4. Application to the eleven-case family

Let $a=2n^2$, $b=20n^2+2n+1$. These are coprime since $b$ is odd and $b\equiv1\bmod n$. Orient any longest gap forward as in the main proof. The corner bound and the upper wall give $EL\to7/4$ and therefore
$$
                 HL\to42/23,\quad d\to105/22,\quad
                 R(42/23)/8=83/176 .
$$
The starting phase pair lies within $O(1/H)$ of $P=(15/4,1)$ or $Q=(17/4,17/4)$. We recall the argument for (3) from [the blocker count](../2026-12-15_blocker_rigidity/README.md#5-the-11-case-family-gives-the-opposite-behaviour). If $\epsilon=js-8m=O(1/H)$ for some fixed $j\ne0$, then along a subsequence $a\epsilon,b\epsilon$ are fixed rationals $r,q$ up to $O(1/H)$, by the two possible starting corners. Thus $br-aq=O(1)$. The quadratic and linear coefficients give $r=q=0$. Now $(8am/j,8bm/j)$ modulo 8 is within $O(1/H)$ of that corner. These are fixed-denominator phases, so equality must hold eventually. That would make $15b-4a$ or $17(b-a)$ divisible by 32, impossible by parity.

Integrating the rectangle density gives $|W|/H\to(2-\lambda)^2/(16\lambda)=1/966$. The smallest speed $a$ satisfies $a/H\to1/24$. It remains to check the slower speeds at the two times in (4). At the forward time the limiting displacement in the two coordinates is $(35/176,350/176)$. The resulting phase pairs are
$$
                 (695,526)/176\quad\text{or}\quad(783,1098)/176.
$$
Both lie strictly inside the six safe strips by substitution. They are inside the neighboring gap. The displacement in the $E$ form passes its next lower wall and the other five strips are unchanged. At the backward candidate the displacement constant is $42/23-105/22$. From $P$ this leaves $b$ inside its forbidden strip around 0. From $Q$ it leaves $C$ inside its forbidden strip around 16. These are strict exclusions.

Consequently, for **every** choice of longest gaps along the sequence, the optimal common minimum over the whole safe set tends to $83/176$ of a lap. Up to reflection, every asymptotically optimal time is within $o(1/H)$ of the forward choice from (1). The large number of blockers forces a very specific location for the best second time.

## 5. Counting and optimizing without enumerating the blockers

The same calculation works for **any** positive rational interval $[s,t]$ and integer threshold denominator $N\ge3$, with time and phase scaled by $N$. Write $s=a/b$, $t=c/e$ in this section, with positive denominators. A speed in the range $H<w<2/(t-s)$ blocks exactly when
$$
                         wt-1<Nm<ws+1
$$
for some integer $m$. The number of such integers is either zero or one, and is
$$
         \left\lfloor\frac{aw+b-1}{Nb}\right\rfloor
         -\left\lfloor\frac{cw-e}{Ne}\right\rfloor .           \tag{7}
$$
The minus one in the first numerator accounts for strictness. Summing (7) over any speed range takes two Euclidean floor sums from Section 2. Binary search on cumulative counts recovers a blocker of any given rank.

**Extreme phases at a proposed time.** Fix $z=p/q$ with $q>0$, and keep the same strip index $m$ as above. To count phases $wz-Nm<T/q$, replace the lower bound $wt-1$ by
$$
                    \max(wt-1,(wp-T)/q).
$$
Only the order of these two linear functions and the upper bound $ws+1$ matters. Split at the two possible crossings with the new line, isolating an exact integer crossing when necessary. On each piece the result is zero, the original difference in (7), or the same difference with second floor $\lfloor(wp-T)/(Nq)\rfloor$. All phases have denominator dividing $q$, so binary search on $T$ gives the exact minimum and maximum. A second search in speed order gives an attaining speed. These signed phases use the unwrapped band of the original blocker and need not already lie in $[0,N]$.

**Two active constraints.** On an interval $[u,v]$ where all the signed phases stay in $[0,N]$, a common scaled clearance $R$ is possible exactly if
$$
       \max\left(u,\max_{(w,m)}\frac{Nm+R}{w}\right)
       \ \le\
       \min\left(v,\min_{(w,m)}\frac{N(m+1)-R}{w}\right).
$$
It follows that at most two speeds suffice to certify the best value **on that interval**. If the optimum is interior, a rising line and a falling line meet. If it occurs at a boundary, one speed and the boundary suffice. To find the value, start with the time suggested by (1), clipped to the interval. Query the two extreme phases. Optimize for the speeds found so far by comparing every lower bound with every upper bound. Query the resulting optimal time against the full list. Whenever the achieved value falls short of the proposed optimum, at least one new speed must enter. This proves finite termination without a bound of two on the number of search iterations.

**Global verification.** The code [blocker_counts.py](blocker_counts.py) implements these queries with integers and rational numbers. [count_examples.py](count_examples.py) then uses blocker differences as in (2) to search the entire circle for competing times. A short list is enough for the upper bound only when the resulting intersection has actually collapsed to the stated optima. The check for all blockers at those times uses (7) and the extreme-phase queries. This is a different purpose from [one fixed subset recognizing every short arc](SHORT_LIST.md).

For $n=10^9$ the height is $48{,}000{,}000{,}004{,}000{,}000{,}002$ and there are $49{,}689{,}441{,}007{,}148{,}962$ blockers. An upper certificate uses 26 of them. The exact optimal ordinary time, up to reflection, and the optimal common distance are
$$
     \frac{37714285667214285739}{100571428571619047619},
       \qquad
     \frac{15809523813444444494}{33523809523873015873}.
$$
The [full output](counts.txt) includes seven sizes along this sequence. These additional computations are independent of the Lean theorem for $n=1000$.

~~~sh
python3 -B count_examples.py | diff -u counts.txt -
~~~

This also checks the counts and recovered speeds against the stored 8,087 earlier blocker lists and 2,000 additional direct tests. The latter include negative coordinates and coincidence with strip boundaries.
