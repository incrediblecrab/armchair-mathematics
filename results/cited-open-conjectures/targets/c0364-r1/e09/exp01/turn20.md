REPORT:

**No counterexample was found.** The recession-direction hypothesis gives a sharp lower bound of **nine** on one unbounded family of rank-eight boundaries and a lower bound of **four** on several others. This favors the conjecture; it does not settle the full \(\delta_1=1\) slice.

**Sharp result.** Impose the residual width, equal-block cost, and Horn-strictness conditions from the research log. Suppose \(\delta_1=\delta_7=1\), each partition has at most three distinct parts among rows 2–7, and at least one of the four top or bottom input gaps is zero. The minimum base coefficient is exactly **9**, without any upper bound on the partitions. Of 750 ordered support/endpoint patterns, 116 were excluded as empty. The others reduced, up to input swap and simultaneous duality, to 162 representatives with **351 terminal boundaries**. Every terminal boundary had at least nine tableaux.

The minimum is attained at
\[
\lambda=\mu=(5,5,4,4,2,2,2,0),\qquad
\nu=(9,8,8,6,6,5,5,1).
\]
Its deficits are \((1,3,3,5,3,2,1)\), and its three equal-block costs are \(5,5,3\). Here is the full LR certificate: the first two skew rows are `1111/222`, and the ordinary LR rule gives exactly these completions. Slashes separate rows, written left to right.

| Rows 3–4 | Possible rows 5–8 |
|---|---|
| `1333/24` | `2445/356/467/7` |
| `1333/44` | `2255/346/467/7`, `2255/366/477/4`, `2455/366/477/2` |
| `2333/34` | `1445/256/467/7` |
| `2333/44` | `1355/246/467/7`, `1355/266/477/4`, `1455/266/377/4`, `1455/366/477/2` |

**Why the lower bound is size-independent.** The reduction first compressed positive endpoint gaps using paired columns of heights 1 and 7. It then used 106 verified feasible center directions, retaining those that preserved each support. For a cell \(C=\{x:c_i+A_ix\ge0\}\), subtracting \(C+r\) retains precisely the union of slabs \(0\le c_i+A_ix<A_ir\) over \(i\) with \(A_ir>0\). Exact integer-set arithmetic verified boundedness of the remainder before leaf enumeration. The width-three search was only a source of directions, **not** a cutoff on the boundaries being excluded. Adding back an integer hive injects the leaf tableaux into the original fiber. The slab/ray/tableau audit digest was `4f7a593ef8f8a142b2bc1e19c5a6045454cf893d54f9fd5c25d0e73c301c95c1`.

Two further ray reductions did **not** require \(\delta_7=1\). With singleton endpoint blocks and middle block lengths a permutation of \((1,2,3)\) on each side, 33 of 216 ordered cells were empty; the remaining 183 had at least four tableaux throughout, from 1,619 representative leaves. With a common leading triple block and one equal adjacent pair in each five-row tail, optionally a second disjoint pair on one side, all 208 ordered cells passed, from 12,475 representative leaves.

**What remains open.** For a common leading pair on all three sides, the tableau-displacement test excluded every delayed-row class when at least one input breaks after row 2. When neither input breaks there, the canonical delayed-row classes \((4,5)\) and \((5,6)\) remained unresolved: the solver returned `unknown`, not an exclusion. No coefficient-three leaf or stretching counterexample emerged.
