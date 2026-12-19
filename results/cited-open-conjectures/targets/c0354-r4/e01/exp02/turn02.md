REPORT:
**No counterexample.** The largest rank-split family tied the exact product benchmark \(M\) in both cases. Unequal quotas gave no gain.

| \((n,p,q)\) | Quota triples tested | One maximizing \((a,b,c,u,v)\) | Low count | High count | Total \(=M\) | Total \(-M\) |
|---|---:|---|---:|---:|---:|---:|
| \((29,3,3)\) | 2,600 | \((13,15,13,8,6)\) | 24,866,092 | 22,491,148 | 47,357,240 | 0 |
| \((35,4,4)\) | 4,060 | \((16,18,16,10,7)\) | 978,817,316 | 897,819,828 | 1,876,637,144 | 0 |

For every \((c,u,v)\), the sweep counted the two disjoint rank ranges by exact binomial sums and maximized independently over all admissible \(a,b\). The benchmark was computed separately by maximizing the product of the two factor sizes from Theorem 1.1 over all block splits. Exactly four quota triples tied \(M\) in each case. After optimizing the witnesses, the next-best triples fell short by **1,019,216** and **43,240,444** sets, respectively.

The displayed ties are themselves products. For \(n=29\), the family requires at least 8 of the first 13 coordinates and at most 6 of the last 15. For \(n=35\), it requires at least 10 of the first 16 and at most 7 of the last 18. In each case the middle coordinate is unrestricted: on low ranks the prefix condition already forces the suffix cap, and on high ranks the explicit suffix witness enforces it. This rules out the proposed construction as a source of counterexamples at these two parameters, not the possibility of a counterexample elsewhere.
