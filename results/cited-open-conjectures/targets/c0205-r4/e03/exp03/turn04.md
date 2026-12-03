REPORT:

**The proposed split is ruled out.** Degree-correct, quotient-preserving lifts exist: one passed all 79 vertex-deletion tests for strong 3-connectivity. But in **every** such strongly 3-connected lift, deleting \(1\to5\) preserves strong 3-connectivity. None is minimal.

I labeled the split fibers \(\{0,9\},\{6,10\},\{8,11\}\), with the original label outdegree-3 in each pair; swapping copies makes this without loss of generality. If \(1\to5\) were critical, then for some \(|S|\le2\), vertex 1 could not reach 5 in \(D-S-(1\to5)\). Its reachable set \(L\) would therefore have \(1\to5\) as its sole arc to \(R=V\setminus(L\cup S)\) in \(D\).

I enumerated every such partition with \(1\in L,\ 5\in R\). For each, I kept **all** permitted arcs except the other \(L\to R\) arcs. If this maximal graph misses a degree lower bound or a required seed arc in the quotient, no subgraph can restore it.

| \(\lvert S\rvert\) | Partitions | Pass degree lower bounds | Retain quotient | Pass both |
|---:|---:|---:|---:|---:|
| 0 | 1,024 | 0 | 12 | 0 |
| 1 | 5,120 | 0 | 124 | 0 |
| 2 | 11,520 | 1 | 556 | 0 |

The **only** partition surviving the degree test was \(S=\{0,11\}\), \(L=\{1,8\}\). It puts \(4\in R\), so the mandatory singleton arc \(1\to4\) is a second crossing. This excludes all 17,664 potential witnesses independently of the SAT result. It rules out this split, not the general \(k=3\) analogue; no counterexample was found.
