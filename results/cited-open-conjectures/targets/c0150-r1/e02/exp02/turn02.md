REPORT:

**No counterexample in the prescribed family.** Among all 2,193 nonisomorphic trees on 10–13 vertices, there were 362 unordered pairs of adjacency-cospectral cores. For each pair, attaching \(r=1,2,3,4\) leaves per vertex gave **1,448 comparisons**. Every pair differed at \(q=3\) modulo \(998244353\), and every pair also differed at \(q=243\). Thus the hypothesis is ruled out in the tested range; Conjecture 2.11 remains open.

| Core order | Cospectral pairs | Corona comparisons | Fewest unmatched partitions | Product of squared differences at \(q=3\), mod \(998244353\) |
|---:|---:|---:|---:|---:|
| 10 | 4 | 16 | 14 | 688312558 |
| 11 | 33 | 132 | 16 | 90553959 |
| 12 | 70 | 280 | 25 | 84869374 |
| 13 | 255 | 1,020 | 40 | 871144713 |

The **unique closest pair** had 10-vertex cores and matching vector \((1,9,26,28,9,0)\). To rebuild them, start with two adjacent hubs and attach two disjoint paths at each hub, measuring lengths in edges. Core \(A\) has path lengths \((3,1)\) at each hub; core \(B\) has \((4,2)\) at one hub and \((1,1)\) at the other. Only 14 component-partition counts differ. For \(r=1,2,3,4\), respectively, the full \(A-B\) specialization differences at \((3,243)\) were
\[
(976074891,481796472),\quad (979632681,970802533),\quad
(283553043,294616569),\quad (684638745,57184809)
\pmod{998244353}.
\]

The certificate uses the stable specialization itself: for cores of order \(m\), I summed \((N_A(\lambda)-N_B(\lambda))(-1)^{m-\ell(\lambda)}\prod_{j\in\lambda}W_j(r)\) over the unmatched partitions. Every denominator \(1-q^k\) through \(k=65\) was invertible at both points. Consequently, each nonzero residue proves inequality of the exact rational functions, not just disagreement of truncated series.
