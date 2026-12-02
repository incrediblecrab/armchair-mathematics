REPORT:

**The fixed-color gap hypothesis is false.** I found a simple cubic graph with a minimum 2-factor of oddness four and a specified four-coloring of its matching contraction for which **0 of 81** gap transversals work. It is **not** a counterexample to \((1^{2},2^{4})\)-packing edge-colorability: changing the color of just one matching edge gives a verified coloring.

**Rebuild the graph.** Start with a cycle on \(0,\ldots,14\) and three cycles on \(o,\ldots,o+10\), where \(o=15+11h\) for \(h=0,1,2\), all in increasing cyclic order. Add the edges
\[
(0,3),(5,8),(10,13),(4,9),(14,25),(36,47).
\]
For each \(h\), add \((1+5h,o+2),(2+5h,o+7),(o+1,o+8)\). For \(j=0,1,2\), take \((a,b)\) to be the \(j\)-th pair of \((0,5),(3,9),(4,6)\), indexed from zero. Set \(q=48+12h+4j\). Add the four-cycle \((q,q+1,q+2,q+3)\) and edges \((o+a,q),(o+b,q+2),(q+1,q+3)\). The graph has 84 vertices and 126 edges. The displayed cycles form \(F\); all other edges form its perfect matching \(M\).

**Minimum-factor certificate.** Suppress each four-vertex diamond to the edge \((o+a,o+b)\). On this 48-vertex base, exhaustive perfect-matching enumeration gave **1,331** complementary 2-factors, all with four odd cycles. The enumeration branches on the partner of the least unmatched vertex and counts odd components in the complement at each leaf. A base factor omitting a suppressed edge lifts uniquely there, by adding the even square; one using the edge lifts in two ways, both replacing it by a path with four new vertices. Thus lifting preserves odd-cycle count and exhausts the factors. The exact expanded histogram was **123,501 factors, all of oddness four**. The four odd cycles of \(F\) have total length \(15+11+11+11=48\), within the stated odd-length search budget.

**Gap certificate.** Label the central cycle by `012031201320123`. Label leaf \(h\) by `01201320123`, replacing each digit \(c<3\) by \((c+h+2)\bmod 3\). On each diamond, label its cyclic vertices \(A,t,B,t\), where \(A,B\) are the labels at \(o+a,o+b\) and \(t\) is the least color outside \(\{A,B\}\). Color each edge of \(M\) by its common endpoint label. Exact line-graph distances verify that these are four induced matchings and give the following **complete** gap lists, all with sole available color 3:

| Cycle | Eligible gaps |
|---|---|
| Center | \((1,2),(6,7),(11,12)\) |
| Leaf at offset \(o\) | \((o+1,o+2),(o+2,o+3),(o+7,o+8)\) |

Choosing central gap \((1+5h,2+5h)\) blocks **every** gap of leaf \(h\): its endpoints are matched to \(o+2\) and \(o+7\), which together meet all three leaf gaps. This accounts for all \(3^4=81\) failures without relying on a solver verdict.

**Unrestricted certificate.** Recolor only matching edge \((46,78)\) from 0 to 1. Now choose gaps \((11,12),(16,17),(27,28)\) in color 3 and \((37,47)\) in color 0. Alternate ordinary colors 4 and 5 on the remaining paths and even cycles. All 126 edge assignments passed the line-graph distance check. Thus the obstruction is specifically to keeping the contraction coloring fixed; it does not refute either colorability assertion in the paper.
