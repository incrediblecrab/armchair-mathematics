REPORT:

**No mask passes complementary-half closure.** At \((k,\nu)=(6,24)\), 604 of the 1,280 symmetry-restricted masks have \(\delta(G)\ge14\). The same six-matching fails to extend in all 604, so none reaches the minimality test.

Label the cliques of \(P\) by \(0\!:\!2,\ 3\!:\!5,\ 6\!:\!10\) (inclusive), the barrier triangle \(T\) by \(11\!:\!13\), the two other triangles of \(Q\) by \(14\!:\!16,\ 17\!:\!19\), and the singletons by \(20\!:\!23\). The surviving six-matching is
\[
M=\{(1,11),(3,12),(0,2),(4,5),(6,7),(8,9)\}.
\]
Its uncovered half is \(S=\{10,13,\ldots,23\}\). Removing \(10\) and \(13\) from \(S\) leaves six odd components of orders \(3,3,1,1,1,1\). Each needs a distinct vertex of \(\{10,13\}\) to match outside itself, so \(M\) cannot extend. The exact counts \((p(S),p(V\setminus S))\) were \((0,24)\) for 54 masks, \((0,36)\) for 256, and \((0,54)\) for 294.

**Dropping the symmetry restriction does not rescue the construction.** The count was **1,742,723,832,956,480** labeled cross-edge deletion masks with \(\delta(G)\ge14\), all rejected. Vertices \(1\) and \(3\) each start at degree 15, so each retains at least two neighbors in \(T\). Choose distinct retained neighbors \(i,j\in T\) for \(1,3\) respectively, and replace \((1,11),(3,12)\) in \(M\) by \((1,i),(3,j)\). Vertex \(10\) and the unused vertex of \(T\) give exactly the same six-odd-component obstruction. This rules out the entire fixed \(P,Q\) construction, not the conjecture.
