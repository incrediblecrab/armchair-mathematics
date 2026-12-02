REPORT:

No counterexample was found. Moving the labels \(1,2,3\) changed the coefficients, but the array count and product coefficient agreed in all **3,306** comparisons.

| Rank | Boundary labels permuted | Cases up to reversal | Weights checked | Unequal coefficients |
|---|---|---:|---|---:|
| 3 | \((0,1,2,3)\) | 12 of 24 ordered boundaries | \(0\)–\(72\), inclusive | 0 |
| 4 | \((0,0,1,2,3)\) | 30 of 60 ordered boundaries | \(0\)–\(80\), inclusive | 0 |

At rank 4, swapping the second and third labels from \((0,0,1,2,3)\) to \((0,1,0,2,3)\) changed the weight-80 coefficient from **72,231,864,285** to **96,967,269,261** on both sides.

The array transfer rejected any maximum path-prefix sum above 6, counting boundary labels in path sums but not in partition weight. The independent integer product expansion retained repeated theta residues with multiplicity. Row reversal preserves the array count, and the product coefficients were checked in both orientations. This rules out a counterexample from these permutations through four periods at each rank; it supports, but does not prove, Conjecture 4.2.
