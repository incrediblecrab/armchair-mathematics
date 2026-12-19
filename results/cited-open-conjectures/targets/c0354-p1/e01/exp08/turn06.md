REPORT:

**No merged Hilton–Milner trade beat or tied the best disjoint product** in 1,037,875 block and center configurations covering \(2\le p\le q\le8\), \(p+q\le n\le81\), and both boundary radii \(k,\ell\ge2\). The comparison covered every placement of the exceptional sets, using exact integer bounds and complementary-trace counts. This hypothesis looks unpromising; the result does not prove the conjecture.

At \(n=27,\ p=q=2\), I enumerated all 20,602 joint trace cases up to symmetry. The best product has cardinality \(B=2(1586)(6476)=20,541,872\), by Katona’s formula. The relevant trades rank as follows:

| Trade | Overlap | \(k,\ell\) | Cardinality \(N\) | \(N-B\) |
|---|---:|---:|---:|---:|
| Best overall | 1 | 6, 7 | 20,499,963 | −41,909 |
| Best with overlap at least 3 | 3 | 7, 7 | 19,477,928 | −1,063,944 |
| Supplied common-petal trade | 3 | 7, 7 | 19,477,916 | −1,063,956 |

For the first row, use the same shared center on both blocks, 12 and 14 private points respectively, and entirely private exceptional sets of sizes 6 and 7. The two complementary center traces give exactly \(1587\cdot6469+1580\cdot6477=20,499,963\). For the other rows, take overlap \(\{x,y,z\}\), centers \(x,y\), and 12 private points per block. The best exceptional traces are \(\{z\},\{x,z\}\), with each exception filled to size 7 privately. Changing the second trace from \(\{z\}\) to \(\{x,z\}\) gains **12 sets**, but leaves a deficit exceeding a million. The maximum decreased at every larger feasible overlap.

There is also an exclusion with **no upper bound on \(p,q\ge2\)**. For \(2\le k,\ell\le12\), exact rectangle bounds and integer forward differences certified \(N-B\le-4\) at overlap 3 and \(N-B\le-3\) at every overlap \(4\le c\le k+\ell\). Both margins are attained: \(k=\ell=p=q=2\) gives \(6-10=-4\) at \(c=3\) and \(2-5=-3\) at \(c=4\). Overlaps 1 and 2 cannot win at any such radii: Harris bounds the joint measure by the product of the traded marginals, each strictly smaller than its full-star marginal, and the two full stars’ active blocks fit disjointly in \([n]\).
