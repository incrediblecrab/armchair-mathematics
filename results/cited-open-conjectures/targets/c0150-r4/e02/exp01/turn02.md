REPORT:

**No counterexample survived.** All 9,181 graft comparisons had unequal stable principal specializations at \(q=3\) modulo \(998244353\). The evaluation at \(q=9\) also separated every pair. This rules out the graft hypothesis throughout the requested range, not Conjecture 2.11 in general.

Of 12,987 unlabelled hosts, only eight had vertices \(u,v\) in different automorphism orbits with \(H-u\cong H-v\). Each had exactly one such pair. I tested all eligible rooted limbs: 48, 115, 286, and 719 of orders 7, 8, 9, and 10, respectively, subject to \(|H|+|K|\ge20\).

| Host order | Hosts examined | Qualifying pairs | Graft comparisons | Product at \(q=3\) | Product at \(q=9\) |
|---:|---:|---:|---:|---:|---:|
| 11 | 235 | 1 | 1,005 | 911447535 | 907395430 |
| 12 | 551 | 0 | 0 | 1 | 1 |
| 13 | 1,301 | 1 | 1,168 | 330126256 | 760005375 |
| 14 | 3,159 | 3 | 3,504 | 864529213 | 585950882 |
| 15 | 7,741 | 3 | 3,504 | 617479928 | 968569487 |

The products are exact exclusion certificates. For each comparison, joining the roots by an edge excludes precisely the colorings where their colors agree. Hence \(P_{T_v}-P_{T_u}=L((F_{H,u}-F_{H,v})F_K)\). Each table entry is the product over its row of \(\bigl[D_{|H|+|K|}(P_{T_v}-P_{T_u})\bigr]^2\) at the indicated \(q\), modulo \(998244353\). All denominators through order 25 were invertible, so a nonzero product excludes equality for every graft in that row.

The explicit chain seeds also separate by small integer coefficients. For three blocks, grafting an endpoint of a 9-vertex path at \(x_1\) versus \(x_2\) gives the first difference at \(q^9\): **0 versus 1** proper coloring of weight 9. For four blocks and an endpoint-rooted 7-vertex path at \(x_1\) versus \(x_3\), the first difference is at \(q^{11}\): **4 versus 8**.
