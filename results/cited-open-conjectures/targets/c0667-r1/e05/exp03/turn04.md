REPORT:

**No counterexample exists among the 53,177,412 unordered equal-radius edge joins with both limbs of order \(h=15,16,17,18\).** At each order, only the winning balanced double comet attained \(G_{2h}\). All 33,323,488 joins of nonisomorphic unrooted limbs had gap strictly greater than \(8G_{2h}\).

| \(n\) | Joins tested | Winning \(k\) | \(\lfloor 2^{72}G_n\rfloor\) | Exact enclosure of the smallest non-comet \(g/G_n\) |
|---:|---:|---:|---:|---:|
| 30 | 1,365,046 | 6 | 9284550295914833 | \([3.157805,3.157806]\) |
| 32 | 3,627,854 | 6 | 1856910058940744 | \([3.157874,3.157875]\) |
| 34 | 12,571,428 | 6 | 371382011785737 | \([3.157890,3.157891]\) |
| 36 | 35,613,084 | 7 | 63274902045005 | \([3.305221,3.305222]\) |

**Closest near miss.** At every tested order the closest non-comet used two distinct rootings of the same broom. To rebuild it, take two copies of the path \(v_0,\ldots,v_{h-k-1}\), attach \(k\) leaves to the last vertex of each copy, and join \(v_0\) of the first copy to \(v_1\) of the second. For \(h=15,k=6\), the exact certificate is
\[
29318799524248967\le 2^{72}g(T)\le29318799524248968,
\qquad
9284550295914833\le 2^{72}g(C(6,18))\le9284550295914834.
\]
Thus even the closest case loses by more than a factor of three.

**Screening certificate.** Integer matching polynomials and polynomial gcds determined the exact Perron-radius buckets. The overlap bound from \(P_H\pm D_a\) certified a gap above \(8G_n\) for pairs of roots passing the first screen. Of the 2,230 remaining mixed pairs, all had nested intervals; 41 had overlap not certified strictly above \(G_n\). Exact root counts and dyadic isolation of the two largest roots of \(P_HP_J-D_aD_b\) resolved those 41 as strict losses. Floating-point eigenvalues only proposed isolation intervals.

This rules out the hypothesis for these four equal-limb orders, not for unequal limb orders or arbitrary trees.
