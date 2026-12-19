REPORT:
At \(n=262400\), each of \(k=1026,1027,1028,1029\) first crossed below \(q=3/8\) at depth **7**. All four had \(0<q<1\) at every depth from 0 through 10. None yields a counterexample.

The following exact rational bounds hold for all four centers:

| Depth \(j\) | Lower bound on \(10^{12}q_{j,k}\) | Upper bound on \(10^{12}q_{j,k}\) |
|---:|---:|---:|
| 6 | 482816469806 | 509527462062 |
| 7 | 233313052982 | 259808138861 |
| 10 | 8793722 | 20800185 |

The certificate used the 16,384-point Gessel coefficient filter for \(k=1015,\ldots,1040\), retaining angles \(|t|\le73\). Both aliasing and omitted-angle errors were included before outward-rounded ratio propagation. This rules out the proposed failure on the tested stencil, not elsewhere in the row.
