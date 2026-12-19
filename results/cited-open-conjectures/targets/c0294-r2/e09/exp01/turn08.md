REPORT:
**No counterexample found.** The pivot splice proves that every regular five-partite tournament has a 3-balanced cycle for **\(r\ge29\)**. At \(r=9\) it succeeded in all 128 unrestricted regular orientations tested, but that search was not exhaustive. Combined with the supplied results through \(r=8\), the unrestricted range left open here for \((c,k)=(5,3)\) is \(9\le r\le28\).

**Extremal certificate.** Fix a pivot \(x\) in a \(C_6\)-free alignment graph. The graph between \(N(x)\) and the other pivots has at most \(2(r-1)+|N(x)|\) edges: otherwise pruning pivots of degree at most two and paths of degree at most one leaves two pivots sharing a path, each with enough other neighbors to choose distinct end paths. Closing through \(x\) gives a \(C_6\). Summing over \(x\) yields \((D-1)^2\le2r-1\), verifying the proposed bound and its \(r\ge382\) consequence.

Two exact improvements reduced 382 to 29. Enumeration of all 1,024 labeled five-vertex tournaments gave a path-choice rule certifying \(D\ge6r/35\) for some pivot class and alignment. For \(r\ge29\), peel vertices of degree at most two; the remaining average degree is still at least \(6r/35\). Count three-edge paths in this core, excluding turns whose same-side vertices have at least three common neighbors. A \(C_6\)-free graph permits at most one excluded turn per middle edge, and at most two retained paths per endpoint pair, or one if the endpoints are adjacent. The integer degree-product check gave \(P/e\ge75/7\) for the retained path count \(P\). Thus, writing \(n,e\) for the core sizes,
\[
P+e\le n^2/2
\quad\Longrightarrow\quad
n\ge(2e/n)(1+75/7)\ge492r/245>2r,
\]
a contradiction. The resulting \(C_6\) uses three vertex-disjoint four-vertex paths and splices into an actual directed 15-cycle.

**At \(r=9\),** all 128 SAT-generated hosts had indegree and outdegree 18 everywhere. Every one of their 420 pivot triples spliced, producing **53,760 verified 15-arc blocking clauses**. The search stopped at its model limit, not at UNSAT. A less accommodating regular host was the cyclic five-class orientation \(i\to i+1,i+2\), with labels \(0,\ldots,8\), reversing an arc exactly when one endpoint label is below 5 and the other is not. It has exactly **70** splicable triples out of 420: mixed-label-group pivots have opposite neighborhoods, while each same-group triple splices.

The strongest exhaustive \(r=9\) result covers **every regular host with a fixed-point-free, class-preserving automorphism of order three**. Of \(4^{10}=1,048,576\) five-orbit weight configurations, 42,360 failed the sufficient splice test. Each failure had conditional expected source-plus-sink count at least 1; regularity bounds the unconditional mean by \(4000/6561\). Hence at least **95 of the 243** choices of one orbit per class force a splice in every such host. The hypothesis is therefore productive as a positive certificate, but neither a general proof at \(r=9\) nor evidence that Conjecture 1.2 is false.
