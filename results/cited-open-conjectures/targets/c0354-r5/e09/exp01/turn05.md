REPORT:
**No counterexample at slack 10.** The exact computation certified that every \((p,q)\)-family on \(n=p+q+10\) has at most
\[
M=\max_{0\le i\le5} L(p+2i,i)L(q+10-2i,5-i)
\]
members. A product attains \(M\), so \(w(p+q+10,p,q)=M/2^{p+q+10}\). This settles the tested hypothesis in favor of product optimality, not the conjecture at arbitrary slack.

At the near-tie \((n,p,q)=(15,2,3)\), the six product sizes were \((2380,2810,2860,2697,2316,1586)\). Every **shifted** family escaping all six had size at most **2858**. Taking at least four of the first six coordinates and at most three of the last nine gives \(22\cdot130=2860\) sets: any two share at least two of the first six and omit at least three common coordinates among the last nine. Thus \(w(15,2,3)=715/8192\).

**Finite certificate.** For \(2\le p\le q\) and \(p+q\le356\), all **31,329** parameter pairs closed. After removing the six product-forcing anchors, the root conflict-clique cover vector, in lexicographic \((u,c)\) order, was
\[
(1024,386,176,56,11,\;386,110,37,9,\;176,37,7,\;56,9,\;11).
\]
Its dot product with \(\bigl(\binom pu\binom qc\bigr)_{u,c}\) closed 30,148 pairs immediately. The shared rank-gate tree left 14,462 branch–parameter pairs across 309 leaves. All closed with 7,604 integer rectangle covers; none required binary search. For example, on gate path \(((2,4),(3,4),(1,4),(4,4),(0,5))\), the cover at \((14,18)\) cost **215,500**, below the lower-corner \(M(11,16)=217,074\), certifying all 12 pairs in that rectangle. Turn 4’s `audit(decoded, emit=print)` replays the printed preorder and regenerates every branch record and ordered charge vector. The replay checked clique membership and exhausted the residual weights for all **8,159,099** charges.

**Infinite tail.** Write \(N=p+q\). The nonanchors have total weight \(R_{10}=\sum_{r=0}^4 a_r\binom Nr\), with \(a=(1024,562,232,67,12)\), while Vandermonde gives \(6M\ge\binom{N+6}{5}\). The order-zero through order-five forward differences of \(\binom{N+6}{5}-6R_{10}\) at \(N=357\) were
\[
(62{,}754{,}462,\;144{,}105{,}762,\;3{,}186{,}043,\;39{,}597,\;291,\;1).
\]
All are positive, so the degree-five Newton expansion gives \(R_{10}<M\) for every \(N\ge357\). Complementation covers \(p>q\); the case \(\min(p,q)=1\) follows from the paper’s (1.1).
