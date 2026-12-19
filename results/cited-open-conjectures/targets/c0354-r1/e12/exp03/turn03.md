REPORT:

No counterexample. At \((62,12,12)\), the cut-30 and cut-32 products each contain \(P=2,470,802,868,028,531\) sets. Mixing their surviving profiles helped, but every family tested with one or two forced outsider orbits fell strictly below \(P\).

| Forced whole outsider orbits | Cases covered | Exact maximum | Deficit from \(P\) |
|---|---:|---:|---:|
| None | 1 | 2,470,802,868,028,531 | 0 |
| One | 1,277 | 1,923,992,701,529,506 | 546,810,166,499,025 |
| Two compatible | 737,366 | 1,955,255,140,537,306 | 515,547,727,491,225 |

On consecutive blocks \((29,1,2,1,29)\), one maximizing pair is **\((20,0,1,1,7)\) and \((20,0,1,1,8)\)**. Its reversal-complement is the only other maximizing pair. The exact count is forced weight plus surviving common, cut-30-only, and cut-32-only weights, minus the minimum conflict cover:
\[
117,234,146,279,250+1,122,010,121,054,716
+652,763,439,760,575+688,221,204,422,895
-624,973,770,980,130
=1,955,255,140,537,306.
\]
The resulting 1,074 profiles have exact minimum intersection **12** and exact minimum common omissions **12**, including within each orbit. Mixing beats the better surviving product by **27,789,668,780,445** sets for this pair.

The pair result is exhaustive, not just a top-32 search. If \(s_i\) is the optimized singleton score and \(w_i\) its orbit weight, deleting either forced orbit gives the pair upper bound \(\min(s_i+w_j,s_j+w_i)\). Only five compatible pairs had a bound at least as large as the reported pair maximum; exact integer min-cuts settled all five. Mixing helped in 59 singleton cases and all 478 compatible top-32 pairs, so the proposed effect is real—but it cannot beat the product using one or two whole outsiders on these blocks. The unrestricted conjecture is not settled by this test.
