REPORT:

**No counterexample in the specified search.** All 6,276 unequal-order branch pairs with equal Perron root \(\beta>2\) lost to a same-order balanced double comet, across all 978,134 attachment choices. The closest challenger was at order 22: its gap was between **7.97 and 7.98 times** the minimum comet gap.

The table gives exact enclosures. With \(D=2^{40}\), an entry \(a\) means \(a\le Dg\le a+2\). The joined column minimizes over all qualifying pairs and attachments; the comet column minimizes over every legal \(k\).

| Order \(n\) | Branch pairs | Minimum joined gap | Minimum comet gap | Winning \(k\) |
|---:|---:|---:|---:|---:|
| 22 | 291 | 6,024,383,904 | 754,982,286 | 5 |
| 23 | 397 | 5,583,695,108 | 377,488,480 | 5 |
| 24 | 619 | 2,121,513,458 | 188,743,843 | 5 |
| 25 | 909 | 1,879,046,366 | 94,371,862 | 5 |
| 26 | 1,203 | 928,402,093 | 47,185,922 | 5 |
| 27 | 1,043 | 597,127,042 | 23,592,960 | 5 |
| 28 | 1,814 | 621,551,454 | 10,808,638 | 6 |

**Closest challenger, reproducible from scratch:** Branch \(A\) has five paths of lengths \(3,2,1,1,1\) edges meeting at one hub; use the tip of the length-3 path. Branch \(B\) is a path \(b_0,\ldots,b_6\) with two extra leaves at \(b_5\) and three at \(b_6\); use \(b_0\). Join the two chosen tips through one new vertex. Their common \(\beta^2\) is the largest root of \(y^3-8y^2+15y-7\). The order-22 row gives the gap comparison with \(C(5,12)\).

**Exact check:** I enumerated all 5,439 unrooted trees of orders 6–14, computed their characteristic polynomials by the forest matching recurrence, and grouped them by the irreducible factor and isolated largest root for \(\beta^2\). Deleting the joining vertex leaves two top eigenvalues equal to \(\beta\), so interlacing gives \(\lambda_2=\beta\). Above \(\beta\), I evaluated the two vertex-deletion determinant ratios at dyadic rationals, minimizing each side independently. Bisection on the sign of the resulting maximum \(F\) enclosed the smallest attainable \(\lambda_1\) in each group. Comet bounds used exact root counts on the same grid.

The proposed \(\sqrt7\) and \(\sqrt6\) seeds lost by factors greater than **80** and **126**, respectively, even at their best attachments. Equal radii do pin \(\lambda_2\) as predicted, but no attachment tested brought \(\lambda_1\) close enough. This rules out the hypothesis in the specified range, not for larger branches or for trees in general.
