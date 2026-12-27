# Shifted covers beyond 1/88

Standalone verification notes, December 26, 2026. This extends the bundled shifted baseline (`../baseline/shifted/`) and 44-rule joint scheduling (`../baseline/packing/ceiling.py`).

For distinct positive integer velocities and freely chosen phases, write
\[
\Gamma(n)=\inf_{v,s}\max_t\min_{1\le i\le n}\|v_i t+s_i\|,\qquad
E(n)=1/\Gamma(n)-(n+1).
\]
Let \(A\) be the final exact fraction marked **alpha** in [proof.txt](proof.txt). We obtain
\[
\liminf E(n)/n\ge A/(1-A)>1/87.95392>1/88,\qquad
E(n)\ge\lfloor n/88\rfloor\quad(n\ge1{,}787{,}820).
\]
The reciprocal \(1/A-1\) is about **87.95391300159505**, down from 88.024158392. The construction gives \(E(n)\) at least 11,369, 113,689, 1,136,967 and 5,684,811 at \(n=10^6,10^7,10^8,5\cdot10^8\), respectively. All previous guarantees remain available. The 473-velocity target at radius \(1/481\) remains open here.

## New phase choices

For a budget \(N\), take seeds \(2,4,\ldots,2N\) and put \(\delta=1/(N+1)\). At every time two of \(0,2t,\ldots,2Nt\) lie within \(\delta\) on the circle. Choose the least seed \(w\) within \(\delta\) of an integer \(k\). If \(4\mid w\), then \(k\) is odd, since otherwise \(w/2\) qualifies.

[The 24 new rules](rules.txt) have threshold \(T\), pure deletions, then groups of installed velocities with coefficients \(a,b\). Write \(I\) for the installations and \(E\) for the deletions together with all the even members of \(I\). At odd scale \(c\) with \(cT\le N\), remove \(cE\) and install \(cv\) at phase \((a+b\delta)/4\) for every \(v\in I\). If \(w=cq\) with \(q\in E\), write \(wt=k+\delta z\). An installation with \(m=4v/q\) integral and \(mk+a\equiv0\bmod 4\) covers
\[
(-4-b)/m\le z\le(4-b)/m .
\]
This follows by direct substitution. [proof.py](proof.py) checks both residues of \(k\), sorting rational endpoints to prove coverage of \([-1,1]\) for each removed seed. The label of an integer is its remaining factor after stripping all factors 2, 3, 5, 7. Placements using disjoint labels have disjoint velocities.

The key is to choose odd installations on auxiliary labels so that they earn the ordinary saving on their own label and also repair the principal label. Write \(F(x)\) for the ordinary saving at budget \(x\) in the baseline. Suppose an auxiliary template saves \(F(\lfloor T/p\rfloor)+1\) except for a gap \([l,r]\) at seed \(4n\), residue \(k\). An unused odd \(nh\) with \(a=-kh\bmod4\), \(b=-B\) fills this gap if
\[
hr-4\le B\le hl+4 .
\]
Scaling by prime \(p\) leaves that condition unchanged. On the principal label the same installation \(pnh\) can cover a second interval with slope \(4pnh/q\). Different auxiliary labels can cover successive segments or separate gaps. We searched partial templates, then varied phase signs and rational endpoints under these inequalities and solved discrete choices of installations. Only the resulting prescriptions enter the proof. Each auxiliary label is independently rechecked for complete coverage and exactly its ordinary saving at \(T\).

For example, row 64 at \(T=4200\) has labels \(1,23,37\). Its principal label leaves only the portion above \(5/8\) at seed 100, residue 1. Velocity 925 with coefficients \(3,-211/9\) covers \([175/333,247/333]\). Velocity 575 with \(1,-21\) covers \([17/23,25/23]\). They overlap, and neither one alone suffices. Rows 59 and 60 each reserve five labels. The full list of gaps appears in [proof.txt](proof.txt).

## Asymptotic and finite calculations

A row with labels \(H\) has extra saving
\[
w(x)=|E|-|I|-\sum_{h\in H}F(\lfloor x/h\rfloor),\qquad x=N/c\ge T .
\]
There are 71 positive constant windows over 68 rows. Apply the joint scheduling proof (`../baseline/packing/ceiling.py`) with these windows. The set \(P\) of 28 auxiliary primes is unchanged. Write \(c=bm\) with \(m\) supported on \(P\) and \(b\) coprime to \(210\prod_{p\in P}p\). Different \(b\) are independent. At \(X=N/b<Y=624(M+1)\) every active \(m\) is at most \(M\). Use the maximum total weight of disjoint sets \(mH\). Above that range retain the old priority schedule.

If \(D\) denotes the new maximum and \(D^0\) the maximum restricted to rows 0–30, with \(L\) the old rows 31–43 priority contribution integrated on \(X<Y\), then
\[
A=\alpha+\tfrac8{35}\prod_{p\in P}(1-1/p)
\left(\int_0^Y (D-D^0)X^{-2}dX-L\right).
\]
Here \(\alpha\) is the baseline priority density. Each jump \(d_v\) at \(v\) contributes \(d_v/v\) to the integral, including the final jump back to zero. For the finite examples, count eligible \(b\le N/v\) at each jump and add the ordinary savings. For any positive \(s<A/(1-A)\), setting \(h=\lfloor sn\rfloor\) gives \(h/(n+h)<A\) with a uniform positive margin. At \(N=n+h\) this eventually saves at least \(h\), and padding with unused velocities proves the claim.

## Uniform cutoff

[uniform.py](uniform.py) uses nine primes \(11,13,17,19,23,29,31,41,43\). For the first 31 rules and the new rules supported there, optimize over scales \(m\le350000\). Put the old rows 31–43 last and run the [collision sieve](../baseline/shifted/latecheck.py) against all earlier active rows, even if excluded by the scale cutoff. On a piece \([x,y)\) with banned divisors \(B\), count all candidate scales and subtract the count divisible by each banned divisor. This is a lower bound by the union bound.

Write \(C(t)\) for the number of positive integers at most \(t\) coprime to 210. A piece contributes at least
\[
C(N/x)-C(N/y)-\sum_{p\in B}\big(C(N/(px))-C(N/(py))\big).
\]
Apply inclusion-exclusion for the nine primes to the optimizer jumps, add these piece terms and the first 341 ordinary jumps, and combine equal indices. This gives a lower bound \(\sum_v d_v C(N/v)\). For \(v\le30,000,000\) use \(|C(t)-8t/35|\le53/35\) by residue count. For larger indices in increasing order, pair positive units with subsequent negative units. Each pair contributes at least zero by monotonicity, and each unpaired negative unit costs at most \(N/v\). Thus the saving is at least \(aN-e\) with \(89a>1\). The exact calculation gives \(\lceil e/(89a-1)\rceil=11,137,011\).

For smaller \(h=\lfloor n/88\rfloor\), test \(N=89h\) directly. A saving \(k\ge h\) suffices through \(h'=k\), even if the priority score decreases. Keep every chosen placement from the successful budget. At any larger budget \(N'=n'+h'\) with \(n'\ge88h'\), append the new even seeds, which cannot coincide with the old installations since all old even installations are at most \(2N\). Retune every phase using \(\delta'=1/(N'+1)\). The normalized interval tests still hold and the savings stay at least \(k\). Thus jumping to \(k+1\) misses no failure. The first scan leaves its last gap at \(h=59,835\). Through this point count all 68 rules using the full optimizer. The last gap is then at \(h=20,316\), with success partway through that block at \(n=1,787,820\). These are sufficient thresholds, with no minimality claim.

## Scope and replay

[room.py](room.py) applies the omitted-scale bound (`../baseline/packing/ceiling.py`) to these 68 rules. At \(M=450,000\), [room2.txt](room2.txt) bounds the reciprocal from below by about 87.949725, leaving less than 0.00477% relative improvement. This is a limit for these phase choices with full-label reservation and the baseline ordinary schedule. Other rules, compatible partial use of labels and direct radius improvements remain open. This shifted proof relies on freely adjustable phases. It makes no claim of global priority and uses no private general-LRC machinery.

Use Python 3.11 or newer with assertions enabled. All baseline helper modules and data files are bundled in `../baseline/`. From this directory run

~~~sh
python3 -B proof.py | diff -u proof.txt -
python3 -B independent.py | diff -u independent.txt -
python3 -B uniform.py | diff -u uniform.txt -
python3 -B room.py | diff -u room.txt -
python3 -B room.py 450000 | diff -u room2.txt -
~~~

The first two accept **1000** or **25000** for shorter replays. Either cutoff already crosses \(1/88\). Main verification uses a collision sieve and a label-branching optimizer. [independent.py](independent.py) shares the phase input, ordinary ingredients and starting density. It reconstructs the windows, uses direct priority tests instead of the sieve, branches on selecting or skipping rows, and integrates the difference between successive endpoints. The two calculations agree exactly at all three cutoffs, including 207,185 positive spans at the largest cutoff. The longer replays can take several minutes.
