REPORT:

**H3 is ruled out in ranks 9–14.** For every integer \(m\ge2\) and every \(0\le k\le n\) in these ranks, the dual Chow polynomial of \(\mathcal A_n^k(m)\) has exactly \(n-1\) distinct negative zeros. This supports Conjecture 7.3 but does not settle it for other matroids or ranks.

The exact Sturm test covered all 1,350 requested triples. In every case \(G_k\) was square-free of degree \(g=\lfloor(n-1)/2\rfloor\), with variations \((g,0)\) at \((-\infty,0)\). More strongly, the following rational separators work **simultaneously for all \(m\ge2\) and all marks**. Each interval between consecutive entries, including the endpoints \(0\) and \(-\infty\), contains exactly one gamma root.

| Rank \(n\) | \(g\) | Separators, from \(0\) toward \(-\infty\) |
|---:|---:|---|
| 9 | 4 | \(-1/8,-1/2,-1\) |
| 10 | 4 | \(-1/12,-1/3,-1\) |
| 11 | 5 | \(-1/17,-1/5,-1/2,-2\) |
| 12 | 5 | \(-1/25,-1/6,-1/2,-1\) |
| 13 | 6 | \(-1/36,-1/9,-1/3,-1,-2\) |
| 14 | 6 | \(-1/50,-1/12,-1/4,-1/2,-1\) |

**Certificate for unbounded \(m\).** At each marking endpoint \(k=0,n\), I computed \(G_k\) by the grouped-flat recursion. Its coefficients have degree at most \(n-1\) in \(m\): a jump of rank \(j\) contributes at most \(j\) phase choices in the exponent of \(m\), and the terminal jump to the top contributes none. Thus the \(n\) evaluations at \(m=2,\ldots,n+1\) determine each coefficient exactly.

Number the finite test points starting at \(i=0\) for \(0\), and write each as \(-p/q\). I expanded \((-1)^i q^gG_k(-p/q)\) in \(y=m-2\), and likewise expanded the leading coefficient of \(G_k\) for the test at \(-\infty\). **All 844 integer coefficients were strictly positive**; at each rank the minimum was \((n-1)!\). Hence the signs alternate strictly for every \(y\ge0\). Since \(G_k=(1-k/n)G_0+(k/n)G_n\), no intermediate marking can lose a sign change. An independent Möbius-weighted chain computation reproduced the marking interpolation and the known characteristic polynomial at every sampled triple.

Each negative gamma root gives two distinct negative reciprocal zeros of \(H^*\); in even rank the one remaining zero is \(-1\). Changing the phase multiplicity or the number of marks therefore cannot produce a root collision in these ranks.
