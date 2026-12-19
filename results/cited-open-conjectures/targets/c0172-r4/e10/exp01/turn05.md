REPORT:

**The patch hypothesis holds at orders 16–18.** All 32,394,736 outer-face choices passed for every subset of bounded faces marked for stellation. There was no interface failure to test against a deletion core and no candidate counterexample to Conjecture 1.4.

| Parent order | Nonisomorphic parents | Outer-face choices certified | Markings per outer face |
|---:|---:|---:|---:|
| 16 | 30,926 | 865,928 | \(2^{27}\) |
| 17 | 158,428 | 4,752,840 | \(2^{29}\) |
| 18 | 836,749 | 26,775,968 | \(2^{31}\) |

**Exact certificate.** For every parent and outer face \(F\), the search found an edge set \(S\) covering every vertex, using no edge of \(F\), and using at most one edge of each triangular face. This certifies all markings simultaneously. Given a marking, let \(U\) be the vertices incident to no marked face. Flip just the edges of \(S\) with an endpoint in \(U\) to their opposite diagonals. The flips have disjoint face interiors and produce a loopless planar graph. Its proper four-coloring makes \(F\) and every marked triangle rainbow, since none of their edges was removed.

For each \(u\in U\), some incident edge \(uv\) was flipped. If its faces were \(uvx\) and \(uvy\), then \(vx,vy\) survived and \(xy\) was added. Thus \(v,x,y\) are three **open neighbors** of \(u\) with distinct colors. Give each stellation center the missing fourth color: the center sees its three corners, and each touched corner sees the other two corners and the center in three distinct colors. This includes outer corners and does not require the resulting patch coloring to be proper.

A hand-checkable order-16 certificate is the bipyramid over the cycle \(0,\ldots,13\), with apices \(A,B\) and outer face \(A01\). Take
\[
S=\{(1,2),(A,3),(B,4),(5,6),(7,8),(9,10),(11,12),(13,0)\}.
\]
It covers all 16 vertices and satisfies both face conditions. Across the exhaustive search, at most 9, 10, and 10 such certificates per parent sufficed to cover all outer choices at the respective orders.

These patches therefore support the proposed iterated replacement: permute colors to match the rainbow attachment triangle, and the replacement itself satisfies all three corners. **This family is ruled out as an obstruction by that mechanism; the general conjecture remains open.**
