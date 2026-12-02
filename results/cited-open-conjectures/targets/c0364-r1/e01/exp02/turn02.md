REPORT:

**No counterexample: none of the 459 eligible shape–content pairs had base Kostka coefficient 3.** The search covered all three positions of the block of length \(n-2\), both gaps from 1 through 4, and every sorted content of the correct size satisfying strict dominance at each proper prefix.

| \(n\) | Pairs tested (top / middle / bottom) | Exact minimum \(K_{\rho,a}\) (top / middle / bottom) |
|---|---:|---:|
| 5 | 57 / 69 / 57 | 4 / 4 / 4 |
| 6 | 42 / 70 / 42 | 5 / 5 / 5 |
| 7 | 26 / 70 / 26 | 14 / 6 / 14 |

Each count used the paper’s horizontal-strip recursion (Lemmas 4.5 and 4.9): remove a strip of size \(a_n\) and sum over all interlacing predecessor shapes. Counts were uncapped. The middle-block minimum \(n-1\) is attained at \(\rho=(2,1^{n-2},0)\), \(a=(1^n)\): the top-right cell can contain any of \(2,\ldots,n\), and the first column is then forced.

**This search route is ruled out in the specified range.** No pair met the base-three hypothesis, so none required a stretch computation. The result does not settle the general Littlewood–Richardson conjecture.
