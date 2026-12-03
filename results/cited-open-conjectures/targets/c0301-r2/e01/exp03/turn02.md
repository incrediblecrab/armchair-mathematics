REPORT:
**No counterexample through degree 24.** For all three boundary choices, the deduplicated array count equals the theta-product coefficient at every degree \(0\le N\le24\). The predicted local obstruction occurs, but it does not produce a coefficient mismatch.

| \((n,a,b)\) | Row \(a+b\) | Forbidden singleton size | Allowed double size | Decompositions at \(N=24\) | Distinct arrays at \(N=24\) | \([q^{24}]\) product |
|---|---:|---:|---:|---:|---:|---:|
| \((8,2,6)\) | 8 | 3 | 5 | 60,546 | 45,070 | 45,070 |
| \((10,2,7)\) | 9 | 4 | 6 | 69,051 | 57,417 | 57,417 |
| \((12,2,9)\) | 11 | 6 | 8 | 69,395 | 63,688 | 63,688 |

With all other positive frequencies zero, the exact maximum path sum was **3** for each listed singleton and **2** for each listed double. For the coefficient test, I enumerated level-one arrays separately for charges \(a\) and \(b\), added pairs, and deduplicated by the full positive-frequency array. This is exhaustive: ranking occupied copies by longest chain ending at each copy splits every admissible array into two antichains, with the two comparable boundary charges forced into ranks 1 and 2, respectively. I expanded the product independently modulo \(q^{25}\), retaining both theta factors when their residues coincide.

The separated-charge hypothesis is therefore ruled out as a source of counterexamples **in the tested range**. The results support, but do not prove, Conjecture 4.2.
