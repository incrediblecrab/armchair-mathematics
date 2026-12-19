REPORT:

**No counterexample exists among the overlapping joins \(J(d,m,n)\) for \(d\ge2\) and \(m,n\ge2d\).** The exact search excludes \(d=2\), and the path and cop certificates found by the experiment extend to every \(d\ge3\). This rules out the proposed family, not a counterexample to Sivaraman’s conjecture elsewhere.

For \(d=2\), exactly three ordered size pairs are \(P_8\)-free. Here `12/13` denotes the vertex \((\{1,2\},\{1,3\})\).

| \((m,n)\) | Longest induced path | Such paths from a fixed vertex | Exact \(c(G)\) | Initial cops covering every robber start |
|---|---:|---:|---:|---|
| \((4,4)\) | \(P_5\) | 80 | 2 | `12/12, 34/13` |
| \((4,5)\) | \(P_6\) | 768 | 2 | `12/12, 34/34` |
| \((5,4)\) | \(P_7\) | 48 | 3 | `12/12, 12/13, 34/12` |

The path search is exhaustive for unbounded \(m,n\): a \(k\)-vertex witness uses at most \(2k\) elements per coordinate, and enlarging either ground set preserves it. The game verifier reached a losing fixed point for one cop in all three graphs and for two cops on \((5,4)\): **zero of 3,600 ordered two-cop placements** win against every robber start there. Every graph in the \(d=2\) family contains \(P_5\), and the six diagonal vertices on \([4]\) dominate, settling \(k\ge9\).

For **\(d\ge3\)**, let \(a=\lfloor m/d\rfloor\), \(b=\lfloor n/d\rfloor\), and \(r=\min(d,\max(a,b))\). The two certificates are an **induced \(P_{2r+1}\)** and a **winning strategy for at most \(2r-1\) cops**. The computation checked 506 oriented path constructions and the large-ground cop certificates for \(3\le d\le24\). The following argument makes the exclusion independent of that cutoff.

**Path certificate.** For \(r=2\), take disjoint \(d\)-sets \(X,Z\) and a \(d\)-set \(Y\) meeting both. Then \((X,X),(X,Y),(Y,Z),(Z,Y),(Z,X)\) induce \(P_5\). For \(r\ge3\), take disjoint blocks \(D_1,\ldots,D_r\) in the larger coordinate, with \(e_i\in D_i\). Interleave the blocks with bridges \((D_i\setminus\{e_i\})\cup\{e_{i+1}\}\), then duplicate each endpoint. In this list of length \(L=2r+1\), the only nonconsecutive intersections are at positions \((1,3)\) and \((L-2,L)\). In the other coordinate use distinct \(d\)-subsets of \([2d]\), complementary at precisely those two pairs of positions and intersecting everywhere else. This is possible because there are \(\binom{2d}{d}/2\ge L-2\) complementary pairs. The join rule now gives exactly the path edges in either orientation; no nonconsecutive vertices have equal first coordinate.

**Cop certificate.** If \(\max(a,b)\le d\), take maximal disjoint block lists \(A_1,\ldots,A_a\) and \(B_1,\ldots,B_b\). The \(a+b-1\) cops at all \((A_i,B_1)\) and \((A_1,B_j)\) dominate: every robber label hits a block on its side, so its two intersection statuses agree either at the center or on one arm. This uses at most \(2r-1\) cops.

Otherwise \(r=d\). Start cops on \(d+1\) disjoint blocks in the larger coordinate, all with the same opposite label \(C\). A robber avoiding immediate capture must miss every block with its label \(T\) and hit \(C\) with its other label \(U\): it cannot hit all \(d+1\) blocks. Each cop now copies \(U\) and takes \(T\) with one element replaced by a private element of its block, cycling the omissions. These moves are legal. A reply hitting \(T\) hits some modified label because some cop retained the shared element. A reply missing \(T\) misses some modified label because it cannot contain all \(d+1\) private elements. Thus every reply changing the robber’s first-coordinate layer is covered. For same-layer replies, either all cops copied that layer, or one extra cop, initially duplicating the first, moves into it using an opposite label disjoint from \(C\). Capture takes at most two cop turns, with \(d+2\le2r-1\) cops.

Consequently, \(P_k\)-freeness forces \(k\ge2r+2\), exactly where the certified bound \(c(G)\le2r-1\le k-3\) suffices.
