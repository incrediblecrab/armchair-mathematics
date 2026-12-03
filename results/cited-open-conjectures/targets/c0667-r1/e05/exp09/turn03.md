REPORT:

**No counterexample.** All 137,280 triples with \(k\ge0\), \(1\le a<b\), and \(n=3k+2a+b+4\le199\) satisfy \(g(T)>G_n\). Among the 113,459 triples with \(k\ge4\) and \(21\le n\le199\), only \((4,1,3)\) came within a factor of 100 of the best comet.

| Case | \((k,a,b)\) | \(n\) | Best comet | Exact interval for \(g(T)/G_n\) |
|---|---:|---:|---|---:|
| Proposed seed | \((6,4,5)\) | 35 | \(C(7,21)\) | \((19402.195203,19402.195204)\) |
| Closest with \(k\ge4,\ n\ge21\) | \((4,1,3)\) | 21 | \(C(5,11)\) | \((82.672505,82.672506)\) |
| Closest with any \(k,\ n\ge21\) | \((0,1,15)\) | 21 | \(C(5,11)\) | \((75.207109,75.207110)\) |

**Exact certificate for the closest \(k\ge4\) case:** take a center with three paths of edge lengths \(2,2,4\) and attach four leaves at each far endpoint. Then
\[
536164215144247576851<2^{72}g(T)<536164215144247576852,
\qquad
6485399383107278372<2^{72}G_{21}<6485399383107278373.
\]
Folding the equal limbs gives a weighted path with squared edge weights \((k,1^a,2,1^{b+1},k)\), where the exponents denote repetitions and the two \(k\) entries are omitted if \(k=0\). Center-deletion interlacing puts the folded block’s second eigenvalue at least as high as the antisymmetric block’s largest. For \(k\ge4\), the ordering is strict: \(r_a<\lambda_2<r_b<\lambda_1\). The gap enclosures use **both folded roots**, isolated by integer sign variations of the path determinant recurrence, not \(r_a\) as a substitute for \(\lambda_2\).

For the full sweep, put \(t=k-1\). For \(k\ge3\), exact determinant signs for all 1,891 feasible \((k,a)\) certified that the induced short-limb comet has radius greater than \(k/\sqrt t+1/(14t^{a+1/2})\), while center deletion gives \(\lambda_2\le r_b<k/\sqrt t\). For \(k\le2\), the tree contains \(Y(2,2,3)\) of radius greater than \(101/50\), while \(\lambda_2<2\). Combined with the paper’s comet upper bound, these tests certified \(g(T)>100G_n\) for 137,123 triples. The remaining 157 strictly lost by direct root isolation against every same-order comet. This rules out the proposed family, not counterexamples among other trees.
