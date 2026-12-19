REPORT:

**No counterexample exists in this replacement family.** The exhaustive search found 553 labeled distance-regular replacements of diameter at least five. Every one has its unique maximum in (2) at \(i=d-1\). None of the 2,047 index-two subcodes \(H\) at either length was itself distance-regular.

| Length | Labeled replacements | Zero or repeated unit generator | Failed distance-regularity | Distance-regular |
|---:|---:|---:|---:|---:|
| 23 | 16,764,930 | 564,972 | 16,199,682 | 276 |
| 22 | 8,380,418 | 517,891 | 7,862,250 | 277 |

There were three distinct score sequences. Writing \(T_i=i^2(1-u_1(\theta_1))/(1-u_i(\theta_1))\), the table lists **all** eligible scores in increasing distance order.

| Length | Count | \(d\) | \(\theta_1\) | Eligible \(T_i\) | \(T_{d-1}-T_d\) |
|---:|---:|---:|---:|---|---:|
| 23 | 276 | 7 | 9 | \(77/8,\ 1925/141,\ 63/4,\ 343/23\) | \(77/92\) |
| 22 | 276 | 6 | 8 | \(28/3,\ 35/3,\ 126/11\) | \(7/33\) |
| 22 | 1 | 7 | 10 | \(42/5,\ 35/3,\ 27/2,\ 147/11\) | \(3/22\) |

**The exceptional length-22 replacement** is the only one with an intersection array different from its parent’s. Its binary generator matrix has ten rows `0x149f << j` for \(0\le j<10\), followed by `0x63a`, with bit \(j\) denoting coordinate \(j\). Its array is
\[
\{22,21,20,16,6,2,1;\ 1,2,6,16,20,21,22\}.
\]
Even its strongest eligible interior score, \(T_5=35/3\), loses to **both** endpoints: \(T_5-T_6=-11/6\) and \(T_5-T_7=-56/33\).

For exhaustiveness, the length-23 parent used the eleven rows `0x149f << j`, \(0\le j\le10\); deleting bit 22 gave the other parent. On the unpunctured code, the 2,048 coordinate masks of weight at most three induced distinct functionals, so their nonzero kernels accounted for every \(H\), also after transporting them through puncturing. Coordinate symmetries reduced the replacements to 122 orbit representatives at length 23 and 234 at length 22. For each representative, the calculation used \(d_{C'}(x)=\min(d_H(x),d_H(x+v))\) and tested the inward, same-layer, and outward neighbor counts. Translation makes the test about zero sufficient. For every survivor, \(\theta_1\) was recomputed from the minimum nonzero dual weight and the cosine recurrence evaluated over the rationals.

Thus replacing one parity check can change the diameter and intersection array, but it does not move the maximum into the interior for either parent. This rules out the hypothesis, not a counterexample elsewhere.
