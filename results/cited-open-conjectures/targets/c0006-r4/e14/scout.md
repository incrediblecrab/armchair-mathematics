**No counterexample identified. The proposed \((3,89)\) search can be ruled out in full:** every one of its 1,296 orders contains a blue \(\mathrm{AP}_{91}\), hence a blue \(\mathrm{AP}_{89}\). This follows from the ordered-path definition without a DP run. It excludes those orders, not other orders of the same graph.

**\((3,89)\): Andrásfai graphs and independent-set blow-ups.** The triangle-free family is classical; the following is a direct deduction for the proposed orders, not a literature attribution. At least one end block \(P\) has 80 vertices. In either possible \(P\), there are two outside types, each blue to all but one type of \(P\):

| Types in \(P\) | Outside type and its sole red neighbour type in \(P\) |
|---|---|
| \(0,3,6,9\) | \(1\) misses \(0\); \(8\) misses \(9\) in blue |
| \(1,4,7,10\) | \(2\) misses \(1\); \(9\) misses \(10\) in blue |

Take the 28 vertices of \(P\) nearest the outer end of the order. For widths 1 and 4, each type occurs at most eight times there. For width 20, at least one of the smallest and largest types is absent. Thus some outside type \(z\) is blue to at least 20 of these 28 vertices. Choose 20 such vertices, and retain the inner 52 vertices of \(P\), a blue clique.

If \(P\) is first, alternate the 20 chosen vertices in increasing order with 19 copies of \(z\) in decreasing order. This ends in \(P\); continue through the inner 52, taking largest then smallest alternately. That gives exactly \(20+19+52=91\) vertices. If \(P\) is last, alternate 20 copies of \(z\) in increasing order with the 20 chosen vertices in decreasing order, then take the inner 52 starting with the smallest. This gives 92. Both traversals start on the left, as required.

**\((7,6)\): anchored enumeration.** McKay and Radziszowski’s classical computation of \(R(4,5)\) is a methodological precedent for extending smaller Ramsey configurations, not a result about these ordered graphs. Here I would retain all 462 anchor orders unless a case is explicitly eliminated: reflection need not preserve the specified left-first blue path. An independent exact check on any candidate mask uses its strictly upper-triangular red adjacency matrix \(A\): \(\sum_{i<j} A_{ij}(A^6)_{ij}\), with ordinary integer powers, counts red \(\mathrm{MC}_7\) copies exactly. Each summand counts increasing six-edge paths with a red closing edge.

**\((11,4)\): forbidden \(0\)-\(1\) matrices.** The classical Füredi–Hajnal viewpoint gives a short independent certificate. For the upper-triangular blue matrix \(B\), the exact blue \(\mathrm{AP}_4\) count is
\[
\sum_{i<j} B_{ij}
\left(\sum_{a<i} B_{aj}\right)
\left(\sum_{i<b<j} B_{ib}\right),
\]
since every copy has the unique traversal \(a,j,i,b\). Pair this with the red matrix check above using \(A^{10}\). A useful baseline for **both** downward searches is \(k-1\) consecutive blue cliques of size \(\ell-1\), red between cliques: a blue path stays in one clique, and an increasing red path uses at most one vertex per clique. This certifies avoidance on 30 vertices in both cases. I do not know a prior result settling either proposed downward instance.
