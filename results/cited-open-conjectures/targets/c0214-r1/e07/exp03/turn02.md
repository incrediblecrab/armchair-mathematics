REPORT:

No counterexample. All 1,428 positive-degree coefficients were strictly positive across the 14 qualifying words at \(k=2,3\). All 102 positive-degree coefficients of the alternating controls were also strictly positive.

| \(k\) | Cells | Alternating control \(L(010101,k)\) | Smallest qualifying \(L(w,k)\) | Minimum/control |
|---|---:|---:|---:|---:|
| 2 | 42 | \(13155029/776363187600\) | \(367503/21565644100\) | \(13230108/13155029\) |
| 3 | 60 | \(3385124203/14604012649306080\) | \(51050417749/219060189739591200\) | \(51050417749/50776863045\) |

The minimizing words were `011001` and `100110` at both sizes. Every qualifying word’s ratio to the alternating control fell from \(k=2\) to \(k=3\), but every ratio remained **above one**: none of the proposed words produced a smaller linear coefficient than alternation.

The coefficients came from exact Pfaffian interpolation and Newton differences, with \(L=\sum_{r=1}^m(-1)^{r-1}\Delta^r\Omega(0)/r\). An independent diagonal transfer using the actual row and column inequalities agreed at \(t=2,3,4\) for all 30 shapes. This rules out the proposed family at the specified parameters, not the general conjecture.
