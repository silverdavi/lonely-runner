# Which part works for any slower core?

Here is a way to test for a partner without reading the list of blockers. It works for any integer target denominator $N\ge4$. Multiply time and phase by $N$, so the forbidden radius is 1 and one lap has length $N$. Write $H$ for the largest slower speed. The [earlier displacement test](../2026-12-15_two_gap/README.md#1-what-really-happens-in-the-8087-cases) used the actual blocker speeds.

## An exact criterion if only the width and the two intervals are known

Take a positive longest gap $I$ of length $L$ with $HL<2$. Measure displacement from its start so it occupies $[0,L]$. A different gap occupies $J=[u,v]$ with $L<u\le v<N$ and $v-u\le L$. We can also reverse the direction, measuring backward from the end of $I$.

To discard all information about the starting phase except what blocking forces, allow arbitrary real $w>H$ and arbitrary initial signed phase $\xi$ with
$$
                H<w<2/L,\qquad -1<\xi<1-wL.
$$
Every actual blocker has these properties. This enlarged problem has an exact solution.

**One gap.** The interval $J$ defeats every such choice of $w,\xi$ if and only if
$$
               (Hv-2,\ 2u/L)\cap N\mathbb Z=\varnothing .       \tag{1}
$$
Equivalently there is an integer $j\ge0$ with
$$
                     Hv\ge Nj+2,\qquad 2u\le N(j+1)L.
$$

Indeed the two open intervals for $\xi$ required to block both are
$$
                (-1,1-wL),\qquad (Nm-1-wu,Nm+1-wv)
$$
for some integer $m$. Each is nonempty since $v-u\le L$. They intersect precisely when
$$
                  wv-2<Nm<w(u-L)+2 .
$$
As $w$ runs over $(H,2/L)$, the interval between the two bounds moves continuously with positive length $4-w(L+v-u)$. Its union is the single open interval in (1). Equality at a boundary is safe. Also $H(u-L)\ge2$ since the intervening forbidden component includes a full forbidden interval of some slower speed at most $H$. Thus $Hv-2\ge0$ and the indicated $j$ can be taken nonnegative.

**One time.** A displacement $p$ in $J$ clears every such choice if and only if it belongs to some closed interval
$$
           \left[\frac{Nj+2}{H},\frac{N(j+1)L}{2}\right].       \tag{2}
$$
This follows from (1) with $u=v=p$. The least possible $j$ is $\lceil 2u/(NL)\rceil-1$. If this first candidate interval misses $J$, all later ones miss too. Indeed the left endpoints increase and the lengths decrease since $HL<2$.

In particular, a neighboring gap starting no more than $(N-2)L/2$ after the end of $I$ gives a common time at its nearer endpoint. For the [eleven-case family](README.md) under the standard width condition, $N=8$ and the wait is $2/E<4L/3$, comfortably below $3L$. The geometry of that family provides much stronger clearance than required.

**Using integer speeds.** One can first replace the open range by the closed real interval $[H+1,\lceil 2/L\rceil-1]$, which contains every possible integer blocker. Use the new endpoints in the two affine bounds before taking their union. If needed, check the open interval $(wv-2,w(u-L)+2)$ separately for each integer $w$ in that range. All tests continue to allow arbitrary starting phases. The converses in (1) and (2) apply only to the enlarged problem. A failure can be caused by a speed or phase that no actual blocker realizes.

## The original 8,087 inputs

[windows.py](windows.py) reconstructs all slower gaps by exact rational intersection and uses the original first longest gap. It tests both directions and all partners within one period. Each input is counted in the first row that works. Only after choosing a partner does it consult the [old lists](../2026-12-15_two_gap/witnesses.txt) to verify the actual clearance.

| First sufficient test | All inputs | Primitive | Multiple blockers | Both |
|---|---:|---:|---:|---:|
| Near endpoint, $j=0$ | 6,597 | 6,535 | 182 | 173 |
| Common time from (2) | 698 | 694 | 3 | 3 |
| Common gap from (1) | 10 | 10 | 0 | 0 |
| Narrow to the closed speed range | 95 | 92 | 4 | 4 |
| Separate winding for each integer speed | 478 | 459 | 41 | 33 |
| Unresolved by these tests | 209 | 156 | 61 | 33 |

Thus **7,295** of the 8,087 cases have a single time certified directly by the continuous range, and **7,878** have a partner certified without using the actual starting phases. The 209 others are successes of the earlier direct calculation. They show the limit of treating initial phase as free, even after using integer speeds. The results depend on taking the same longest gap as in the earlier census.

~~~sh
python3 -B windows.py | diff -u windows.txt -
~~~
