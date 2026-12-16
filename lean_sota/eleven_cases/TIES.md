# One choice even before the longest gap is specified

**Theorem.** For this coprime family, if **any** longest gap has a blocker, the longest gap is unique up to reflection and period translation. All tied longest gaps have the same blocker set. One can choose the partner gap and the common point before choosing the longest gap.

[Uniqueness.lean](Uniqueness.lean) proves both the uniqueness statement and this order of quantifiers in ordinary time. It makes no uniqueness assertion in the absence of blockers. The proof uses [the arithmetic of the four incoming edges](Tie/Arithmetic.lean) and [the orientation lemma](Tie/Orientation.lean).

## Proof

Use scaled time and notation from [the main proof](README.md). The [seven exceptional pairs](SEVEN.md) have exactly two reflected longest gaps modulo the period. For every other pair in the hypothesis, $b\ge2a$ and the longest length $L$ satisfies $DL>3/2$. Also $HL<2$ since a blocker exists.

Orient each longest gap to exit at the upper $E$ wall. Its loss $\tau=7/4-EL$ lies in $[0,1/4)$, the same for every such gap. There are four possible incoming edges, as follows. Write $A=a\tau,\ B=b\tau$. At the start $s$ take $x=as\bmod8,\ y=bs\bmod8$.

| Entry | $(x,y)$ | Integer $q$ | Residue of $q\bmod32$ |
|---|---|---:|---:|
| $P_H$ | $(15/4-\tau,1+2\tau)$ | $8A+4B$ | $15b-4a$ |
| $P_b$ | $(15/4+\tau/3,1)$ | $-4B/3$ | $15b-4a$ |
| $Q_C$ | $(17/4-\tau/3,17/4+\tau)$ | $(12A+4B)/3$ | $17(b-a)$ |
| $Q_D$ | $(17/4+\tau,17/4-\tau)$ | $-4A-4B$ | $17(b-a)$ |

The last two columns follow by substituting in $bx-ay\in8\mathbb Z$. We will use the elementary implication that $ma\tau,mb\tau\in\mathbb Z$ force $m\tau\in\mathbb Z$ by coprimality.

**Entries at different corners.** Taking any one $P$ row and any one $Q$ row makes $4A$ and $4B$ integers. For example, for $P_b$ and $Q_C$ the sum of their $q$ values is $4A$ and $-3q_{P_b}=4B$. For $P_H,Q_C$ use $3q_{Q_C}-q_{P_H}=4A$. For $P_H,Q_D$ use their sum. For $P_b,Q_D$ use $3q_{P_b}-q_{Q_D}$. Then $4\tau$ is an integer, hence zero. Both residues vanish. The first implies $b$ even and the second then gives $a$ even, a contradiction.

**Two entries at the same corner.** If the incoming edge is the same, the starting phases agree. If different, the two rows of that corner give $8A,8B\in\mathbb Z$. Thus $8\tau$ is an integer, so $\tau=0$ or $\tau=1/8$. In the first case both entries coincide. In the second, three times the difference of the two $q$ values is $E=3a+2b$. The residues coincide, so $E$ is a multiple of 96 and $a$ is even. At $P$ the value $-b/6$ must be an integer, forcing $b$ even. At $Q$ the value $-(a+b)/2$ forces the same. Both contradict coprimality.

This proves equality of the starting phases. Since $a,b$ are coprime, equal phase pairs give the same starting time modulo 8. The gaps have equal length. Every integer blocker is invariant under reflection and period translation. The [adjacent-gap theorem](Adjacent.lean) therefore supplies one partner gap and point working for the union over all longest gaps.

## An exact solver with four candidate contacts

[solve.py](solve.py) implements the rule without scanning a period. It returns ordinary times, the full blocker count, and the achieved minima on the whole gap, at the near endpoint and at the common time. The optional `--optimize` flag optimizes on this neighbor. The optional `--short-list` flag gives [a fixed subset for all clearance levels above $1/4$](SHORT_LIST.md).

~~~sh
python3 -B solve.py 3 94
python3 -B solve.py 2000000 20002001 --optimize --short-list
python3 -B solve.py 2000000000000000000 20000000002000000001 --optimize
~~~

For the seven exceptions the solver uses the exact oriented intervals in the proof. Otherwise a blocked longest gap requires $b\ge2a$ and $DL>3/2$. Its $q$ has $|q|<32$ because $2H\tau\le31$ by the corner estimate when $H\ge9$, and $\tau<1/4$ suffices at lower heights. Thus each row above gives just one possible $q$, using the sign of the row. Recover the candidate contact by the Bézout calculation in [the finite proof](SEVEN.md#5-the-kernel-check).

For each candidate, compute the length to the next upper $E$ wall and check safety for all six speeds over that interval. Retain only lengths with $DL>3/2$. Any longer interval would meet the same criterion and a longest such interval would have to be among the four. If none survive, there cannot be a blocked longest gap. Otherwise the winner is longest and its count is exact by [the floor sums](OPTIMAL.md#5-counting-and-optimizing-without-enumerating-the-blockers). A zero count excludes blockers for all longest gaps, since any positive count on another would imply identical lists by the theorem.

The [solver checks](check_solver.py) compare against direct rational intersection for the 982 ordered coprime pairs of height at most 160, all seven exceptions and the original eleven inputs. [Their output](solver.txt) includes the prescribed time and a best time in the chosen neighbor for all eleven, and the two large examples.
