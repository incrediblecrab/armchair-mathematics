REPORT:

**No counterexample exists at orders 76–85.** The exact computation gives a unique minimizing tree up to isomorphism at each order: \(C(12,n-24)\) for \(76\le n\le83\), then \(C(13,n-26)\) for \(n=84,85\). The transition occurs at **84**. This verifies the hypothesis on the tested interval, not the conjecture at all orders.

Let \(B=2^{144}\). In every row, \(L<Bg_n<L+2<O\), and every balanced comet with a different parameter has scaled gap strictly greater than \(O\). The bounds come from integer Sturm counts isolating the two largest adjacency eigenvalues for all 400 comet parameters, paths included.

| \(n\) | Winning \(k\) | \(L\) | Runner-up \(k\) | \(O\) | Surviving cut profiles |
|---:|---:|---:|---:|---:|---:|
| 76 | 12 | 185569004194508421 | 11 | 198699639718907851 | 101 |
| 77 | 12 | 55951159966642891 | 11 | 62834343176660788 | 101 |
| 78 | 12 | 16869909472228037 | 11 | 19869963971890784 | 128 |
| 79 | 12 | 5086469087876625 | 13 | 6143029287681832 | 127 |
| 80 | 12 | 1533628133838911 | 13 | 1773339806441430 | 106 |
| 81 | 12 | 462406280716056 | 13 | 511919107306818 | 106 |
| 82 | 12 | 139420739439901 | 13 | 147778317203452 | 110 |
| 83 | 12 | 42036934610549 | 13 | 42659925608900 | 110 |
| 84 | 13 | 12314859766954 | 12 | 12674612676353 | 114 |
| 85 | 13 | 3554993800741 | 12 | 3821539510049 | 114 |

**Why the comet ranking settles all trees here:** Set \(U=(L+2)/B\). Any minimizer has \(g<U\) and a witnessing edge with both limb radii at least \(\lambda_2\), **allowing equality**. Compression forces the product of the squared attachment Perron coordinates to be less than \(U^2\). The screen tested this necessary condition using rational lower bounds on the hub masses and path transfer, binning the smaller squared radius in steps of \(1/32\) and padding each upper endpoint by \(1/1024\) to cover the larger radius.

All **1,117** surviving unordered cut profiles had zero defect on both limbs and equal leaf counts. Thus each surviving join was already a balanced comet covered by the Sturm ranking. The counts are cut profiles, not distinct trees; no unequal-head or positive-defect join remained unresolved.
