REPORT:
No counterexample was found. Of 4,608 sampled reflection cuts, 4,543 had a nonconstant first occurrence in both halves. **All 4,543 had equal, nonzero offsets** \(i=j\): every pair skipped intervening BRGC ranks, yet the two first-occurrence words themselves differed in exactly one bit. The other 65 cuts were one-sided.

| Length \(n\) | Occupied cuts, \(k=6\) | \(k=9\) | \(k=12\) |
|---:|---:|---:|---:|
| 41 | 502 | 503 | 507 |
| 43 | 507 | 506 | 502 |
| 47 | 503 | 506 | 507 |

The largest observed gap was at \(n=43,\ k=12,\ c=2{,}570{,}968{,}674{,}304\). The nearest first-occurrence ranks were \(a=c-602\) and \(b=c+601\), leaving 1,202 intervening ranks. Here \(a\oplus b=8191\), so \(g(a)\oplus g(b)=4096\): exactly one bit differs.

The sampled midpoint search looks unpromising as a route to a refutation. It supports the stronger claim on these cuts but does not settle it at any of the three lengths.
