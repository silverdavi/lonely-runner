# Independent finite construction beating 1/88

Standalone audit notes, December 26, 2026. This gives a shorter proof of the strict threshold alongside the [stronger schedule](../shifted/REPORT.md). It never takes a previous numerical density as input and never needs a proof of optimality.

Using the 24 [new helper rules](../shifted/rules.txt) and the bundled baseline rule data (`../baseline/shifted/`), the exact rational $A$ in [large.txt](large.txt) satisfies
$$
\liminf_{n\to\infty} E(n)/n\ge A/(1-A)>1/87.965>1/88.
$$
The reciprocal is about 87.96401806. Even the [smaller run](simple.txt) gives a reciprocal of about 87.98402032. The helper selection in this argument is greedy.

## Checks and proof

[simple.py](simple.py) reads the original ordinary templates and verified combinations and the 44 old helpers. It parses the new rows separately. For every helper it verifies its threshold, support, gain, and the union of closed intervals for every displaced even seed and both possible odd numerator residues. In the notation of the phase proof (`../baseline/shifted/previous.py`), it checks $vk/q+a/4\in\mathbb Z$ and extends the covered segment from $-1$ to $1$ using precisely the intervals on which $|vz/q+b/4|\le1$. Endpoints are compared with exact rationals.

1. Use the usual recursion $F(x)$ over ordinary moves through budget $10^9$, holding it constant thereafter. Every threshold of a move or its descendants has the form $7^j T$, so the finite jump list $J$ suffices. These choices are always feasible even for larger budgets. Each jump at $u$ contributes $(8/35)/u$ to the saving per seed, by counting eligible labels coprime to 210.
2. A helper of gain $g$ at scale $c$ reserves all labels $cH$. At budget $x=N/c$ its bonus is $g-\sum_{h\in H}F(\lfloor x/h\rfloor)$. Keep only its positive intervals, computed from the first $g$ ordinary jumps per label. No later jump could restore a positive bonus.
3. Let $P$ be the primes in the helper labels. Each scale has a unique decomposition $bm$, where $b$ is coprime to $210\prod_{p\in P}p$ and $m$ is supported on $P$. Different $b$ cannot share labels. Use helpers only for root budgets $X=N/b<624(M+1)$ and only for $m\le M$. Everywhere else use the ordinary fallback. This makes the calculation finite, with no extrapolation of helper gains.
4. At each budget, sort the active choices by decreasing gain, then increasing number of conflicting choices including themselves, then reserved labels. Take each if all its labels are still free. The resulting gain $G(X)$ is feasible by construction. Components with disjoint labels do not alter each other's order or conflicts. The sweep thus recomputes only components touching each change, before and after the update. Set $G=0$ beyond the cutoff.

For each span $[x,y)$ of constant $G$, count $N/y<b\le N/x$ subject to the coprimality condition. Periodicity gives the following limiting saving per seed, with a finite sum even for $M=10^6$,
$$
A=\frac8{35}\left(\sum_{u\in J}\frac1u+
       \prod_{p\in P}(1-1/p)\sum_{[x,y)}G(x)(1/x-1/y)\right).
$$
For $s<A/(1-A)$ positive and $h=\lfloor sn\rfloor$, the saving is at least $h$ at $N=n+h$ for all sufficiently large $n$, since $h/N\le s/(1+s)<A$. Add distinct unused speeds to reach $n$ if needed. This gives the claimed shifted bound.

## Finite scores

[finite.py](finite.py) independently enumerates eligible actual scales coprime to 210 at each requested $N$. It uses the previous conflict solver only to find a witness. It checks disjointness and budgets, adds full helper gains, and counts the ordinary gains directly on unused labels. There is no asymptotic estimate, decomposition into roots or numerical integration in that count. See [finite.txt](finite.txt). At the first guaranteed $n=1{,}787{,}820$ the witness saves exactly 20,316, as required. At $n=100{,}000{,}000$ the 27,957 helpers save 104,478 and untouched labels save 1,032,489, totalling 1,136,967.

## Replay

Run **python3 -B simple.py**, **python3 -B simple.py 1000000** and **python3 -B finite.py** here. Use Python 3.11+ with assertions enabled. All three share the older ordinary rule input and its feasibility checks. Only the last uses a conflict solver.
