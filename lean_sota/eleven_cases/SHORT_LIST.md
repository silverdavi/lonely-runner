# How many blockers must be watched?

The [main proof](README.md) finds a second gap before inspecting the list of blockers. We can ask a different question. Can we select a few of the **actual** blockers just once and use them to recognize every time at which all the blockers are far from zero?

**Theorem.** Start with any positive interval $[s,t]$ in time scaled by $N$, bad radius $1/N$ in ordinary laps, $N\ge3$ an integer. Let $W$ consist of all integer speeds $w>H$ blocking the entire interval, with $H$ a positive integer. Suppose $s,t$ are rational with denominators at most $D$. There is a fixed $B\subseteq W$ of size $O(1+\log D)$ with the following property. For **every** real time $y$ in ordinary units and every closed circular arc of length $<1/2$ lap, if the arc contains $wy\bmod1$ for all $w\in B$, then it contains the phases of all $w\in W$.

In particular, simultaneously for all $y$ and $r>1/4$,
$$
     \min_{w\in B}\|wy\|\ge r\quad\Longleftrightarrow\quad
     \min_{w\in W}\|wy\|\ge r .
$$
When either minimum exceeds $1/4$, the two minima coincide. For a gap of integer speeds bounded by $H$ at the indicated threshold, one can take $D=H$. This applies to every time of the [strong partner gap](ADJACENT.md) in the eleven-case family. The fixed subset result alone gives no test at the original $1/8$ threshold.

| $n$ in the large examples | All blockers | Vertices of their integer hull | Fixed subset for all short arcs |
|---:|---:|---:|---:|
| $1000$ | $49{,}704$ | $10$ | $38$ |
| $10^6$ | $49{,}689{,}454{,}353$ | $17$ | $72$ |
| $10^9$ | $49{,}689{,}441{,}007{,}148{,}962$ | $25$ | $110$ |

The first row's **38-speed assertion is proved in Lean** in [Compression.lean](Compression.lean). The theorem there quantifies over every real time and every short arc, with the same fixed subset throughout. The general proof below is mathematical. [Reproducible results](short_list.txt) include the 38 speeds. We make no claim that these particular subsets are smallest. A lower bound in Section 4 shows the logarithmic order is necessary in general.

## 1. The integer triangle

Keep the index $m$ of each blocker's forbidden strip. The pairs $(w,m)$ are **all** the integer points of the open triangle
$$
               w>H,\qquad wt-1<Nm<ws+1 .
$$
There is at most one such $m$ per $w$. Let $L=t-s$, $K=2-HL$. If $K\le0$ the list is empty. Otherwise change coordinates to
$$
       x=(ws+1-Nm)/K,\qquad y=(Nm+1-wt)/K,\qquad
       z=1-x-y=(w-H)L/K.
$$
Thus $x,y,z>0$. The first two coordinates put the integer pairs on a translated lattice in the standard triangle. Let $P$ be the convex hull of the integer points in the original coordinates.

**Few vertices.** At each vertex of $P$ pick a largest one of $x,y,z$ and record whether it is in $[1/3,2/3)$ or $[2/3,1]$. Also record the dyadic interval $[2^{-j},2^{1-j})$ containing $x$, using $y$ instead if $x$ was picked as largest. The recorded second coordinate is at least $1/(2D)$ by rationality and $K\le2$. Thus at most $6\lceil\log_2(2D)\rceil$ records are possible.

Two vertices cannot share a record. Call them $p,q$, with $p$ larger or equal in the remaining unrecorded coordinate. Then $2p-q$ is another integer point strictly inside the original triangle. All three coordinates are positive because the ratio in each recorded bin is strictly below two, and the remaining coordinate only increases. This makes $p$ a midpoint, contradicting extremality.

**Why vertices alone need help.** At an ordinary time $y_*$ the map $(w,m)\mapsto wy_*$ is linear, but reducing it modulo one can put different vertices in different copies of the same arc. To interpolate we need one consistent real lift. If selected phases lie in $[l,h]$ modulo one with $\ell=h-l<1/2$, use their unique real representatives in $[l,h]$. Any equality $p+q=r+s$ among selected lattice points gives the same equality among these representatives. The discrepancy is an integer of magnitude at most $2\ell<1$. In particular a selected midpoint has the arithmetic mean of its two selected endpoints.

## 2. A square, three chains, and all the vertices

Suppose there is a lattice basis $u,v$ of the original integer plane and four points of the blocker set
$$
                         o,\ o+u,\ o+v,\ o+u+v .
$$
Select them, together with every vertex of $P$. Select three vertices forming a triangle of largest area. For each of these three include a chain of midpoints as follows.

Starting at $p=o+i u+j v$, choose the square corner $a=o+(i\bmod2)u+(j\bmod2)v$. Replace $p$ by $(p+a)/2$. This is an integer point in the triangle by convexity. In the chosen coordinates the two integers become $\lceil i/2\rceil,\lceil j/2\rceil$, so the chain ends at a square corner. Each initial coordinate has absolute value at most $K^2/(NL)\le4D^2/N$. Indeed it is the absolute determinant of two displacements between points in the triangle with a common origin, bounded by twice the area of the triangle. Also $L\ge D^{-2}$. Thus the three chains use $O(1+\log D)$ points in total.

Now assume all selected phases are on a short arc as in Section 1. Their representatives on the square define an affine real function $F$ agreeing at all four corners by the parallelogram equality. Since $u,v$ are a lattice basis, $F(w,m)\equiv wy_*\pmod1$ at **every** integer point. Reading the three midpoint chains in reverse proves that $F$ agrees with the representatives on the three maximum-area vertices.

Express another vertex in barycentric coordinates relative to these three. Each coefficient is bounded in absolute value by one by area maximality, and their sum is one. The total negative mass is at most one. Thus at that vertex
$$
                        l-\ell\le F\le h+\ell .
$$
Its representative lies in $[l,h]$ and differs from $F$ by an integer of magnitude at most $2\ell<1$. They agree. This is the reason to include every hull vertex in the test. Convexity now puts $F$ in $[l,h]$ everywhere on $P$, proving the assertion.

## 3. When a central square does not fit

Here is a constructive alternative that always works. Apply the linear part of the change to $(x,y)$ from Section 1 to a lattice basis. Choose a reduced basis $u,v$ in these coordinates, so
$$
              |u|\le |v|,\qquad |u\cdot v|\le |u|^2/2 .
$$
To get one, order by length and subtract the nearest integer multiple of $u$ from $v$ when the second bound fails. This strictly decreases the sum of squared lengths. The lattice is discrete, so the process terminates. Reverse a vector if necessary to keep the original integer determinant equal to one.

Take the fundamental parallelogram containing $(1/3,1/3)$. If all four corners belong to the open triangle, Section 2 applies. Otherwise $2|v|\ge1/(3\sqrt2)$, by the distance from that center to the nearest boundary and the triangle inequality. Lines in the $u$ direction through lattice points have spacing at least $\sqrt3\,|v|/2$. The triangle has diameter $\sqrt2$, so at most 14 such rows meet it.

On each nonempty row the lattice points are consecutive. Select both endpoints. On a row of greatest step length $M$ also select the first neighbor of the start if $M>0$. Apply the same halving rule in one dimension from step $M$ down to step 1, selecting the intermediate points. This costs $O(1+\log D)$ points since all speeds lie between $H$ and $2/L$ and different points have different speeds. When $M=0$ there is nothing to prove.

The midpoint equalities force the difference of the two endpoint lifts of the longest row to be $M\delta$, where $\delta$ is the first step in the lifted coordinates. Thus $M|\delta|\le\ell$. On every other row of length $k$ the lifted endpoint difference is congruent to $k\delta$ modulo one. Both have magnitude $\le\ell$, so they agree. Interpolation along the row proves the result for every omitted speed.

## 4. Why logarithmic size is sometimes unavoidable

Suppose $W$ has a time $y_0$ of common clearance at least $23/56$, as it does here. Even a subset that answers just the fixed question “is the common distance at least $1/3$?” for every $y$ must satisfy
$$
                         13^{|B|}\ge |W|/4.                  \tag{1}
$$

Take an integer $Q$ greater than all speeds. For $j=0,\ldots,Q-1$, record the bin of width $1/13$ containing $wj/Q\bmod1$ for each $w\in B$. A largest class has at least $Q/13^{|B|}$ elements. Subtract one fixed index of that class from every member and add the resulting offsets divided by $Q$ to $y_0$. At every one of those distinct times, $B$ has clearance $>23/56-1/13>1/3$. The full list must therefore have clearance at least $1/3$. Consequently the real part of
$$
                  \sum_{w\in W} e^{2\pi i w y}
$$
is at most $-|W|/2$ at each of these times. But the sum of squared magnitudes over the entire shifted $Q$-point grid is exactly $Q|W|$, by summing each geometric progression of frequency $w-w'$. This proves (1).

Along the [dense sequence](OPTIMAL.md#4-application-to-the-eleven-case-family) one can even restrict the question to times safe for the six slower runners. The displayed forward point in that calculation has a fixed positive surplus for the slower runners for large $n$, and gives clearance exceeding $23/56$ for all blockers. Add six bins of sufficiently small fixed width to the class record, one per slower runner. This only changes the bound (1) by a constant factor. Since $|W|\sim H/966$, the logarithmic upper bound in terms of $H$ is best possible in order.

## 5. Using and checking the construction

[short_list.py](short_list.py) finds hull vertices by maximizing a linear form perpendicular to each current edge. The [floor-sum queries](OPTIMAL.md#5-counting-and-optimizing-without-enumerating-the-blockers) give the extremal point, choosing a speed endpoint on a tie. The search starts with the two extreme speeds and splits a segment only when it finds a vertex strictly outside it. Each split inserts a new vertex. Neither the original list nor the set of all slower-safe times is enumerated.

For 49,704 blockers the reduced basis and origin in $(w,m)$ are
$$
  u=(-1001,-782),\qquad v=(73041,57061),\qquad o=(49511523,38679331).
$$
The three vertices used in Section 2 have coordinates $(844,-9),(-107,40),(-735,-30)$ relative to this basis and origin. The [Lean polygon proof](Compression/Polygon.lean) directly deduces ten bounding sides from the three original inequalities by integer rounding. It splits the polygon into ten triangles. [Lift.lean](Compression/Lift.lean) proves the midpoint and interpolation facts. [Compression.lean](Compression.lean) checks the subset, the three chains, the remaining vertex bounds and the conclusion for every real time. The proof does not rely on the Python hull calculation.

~~~sh
python3 -B check_short_list.py | diff -u short_list.txt -
bash check_lean.sh --deep
~~~

The first command compares the construction with direct convex hulls for the 8,087 earlier lists, 800 additional inputs and the large examples through $n=1000$. For all seven large examples it also compares the lattice count from polygon area and boundary length with the Euclidean floor-sum count.
