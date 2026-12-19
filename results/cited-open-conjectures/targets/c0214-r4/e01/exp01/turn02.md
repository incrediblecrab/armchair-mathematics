REPORT:

**No counterexample exists with \(\lambda_1\le 9\).** The exact computation covered all 91,866 nonempty intervals among the 512 strict partitions in this container. The linear coefficient was positive for every connected skew shape and zero for every disconnected one.

| Shapes tested | Positive \([t]\) | Zero \([t]\) | Negative \([t]\) | Least positive \([t]\) |
|---|---:|---:|---:|---:|
| All nonempty shapes | 62,230 | 29,636 | 0 | \(128/109395\) |
| At least 3 minima, 3 maxima, and 2 diagonal cells | 8,510 | 4,512 | 0 | \(167/139230\) |
| Same corner conditions, exactly 2 diagonal cells | 4,168 | 3,118 | 0 | \(3527/2450448\) |

The seed \((8,6,5,3,1)/(5,2)\) has 16 cells, with 3 minima, 4 maxima, and 3 surviving diagonal cells. Its linear coefficient is \(\mathbf{134/45045}\), independently verified by counting linear extensions by descents. The least positive coefficient in the targeted class, \(167/139230\), occurs for \((9,8,7,6,5,3,1)/(4,2)\).

**The search also rules out negative higher coefficients in this container.** Thresholding fillings with values \(0,\ldots,t-1\) gives the count \((Z^t)_{\mu,\lambda}\). The linear coefficients computed by the finite sum \(\sum_{k\ge1}(-1)^{k-1}(Z-I)^k/k\) are the entries of \(\log Z\). Since that matrix is entrywise nonnegative, so is \([t^r]Z^t=(\log Z)^r/r!\) for every \(r\ge1\). This exhausts the proposed compact search and supports, but does not prove, the unrestricted conjecture.
