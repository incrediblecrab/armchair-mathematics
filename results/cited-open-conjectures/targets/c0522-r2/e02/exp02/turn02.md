REPORT:

No counterexample exists in either specified profile. Among **5,689 extendable templates**, deleting any single edge between distinct cells preserved extendability. Every qualifying graph has such an edge, so none is minimally extendable.

| Cell sizes | \(k\) | Labeled templates passing degree and irregularity filters | After equal-size swap deduplication | Extendable | Extendable with unmatchable halves | Minimally extendable |
|---|---:|---:|---:|---:|---:|---:|
| \((2,3,4,4,5,6)\) | 6 | 23,881 | 12,839 | 3,002 | 0 | 0 |
| \((3,3,4,5,6,7)\) | 7 | 29,315 | 15,824 | 2,687 | 25 | 0 |

The exact matching recurrence tested all **1,354** and **2,534** half-occupancies, respectively, comparing positivity \(P(a)>0\) with \(P(w-a)>0\), not the counts themselves. At \(k=6\), only the size-two cell’s internal edge ever had a deletion witness, in 467 templates. At \(k=7\), only edges internal to the two size-three cells had witnesses: 10 templates had one witnessed type and 7 had both.

An explicit \(k=7\) example shows why unmatchable halves must be retained. Number the cells \(0,\ldots,5\) in profile order. Make \(0,1,4,5\) cliques and \(2,3\) independent; include every cross-cell join except \(03,04,12,15\). The minimum degree is **16**. Its only unmatchable half-occupancies are the complementary pair \((3,0,0,5,6,0)\) and \((0,3,4,0,0,7)\): each contains an isolated triangle. For an internal edge in cell \(0\), the residual \(a=(2,0,0,5,6,1)\) gives \(P(a)=P(a-2e_0)=2520\) and \(P(w-a)=1080\), so that edge is indispensable. But **all 11 cross-cell edge types are removable**.

The hypothesis is exhausted for these two profiles and the stated degree filter. It does not settle the conjecture outside them.
