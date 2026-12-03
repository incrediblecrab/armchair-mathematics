REPORT:

**No counterexample.** Across the 14 requested bulk splits, none of the 350 minimal table pairs beat the maximum product size \(M\). Exactly 48 tied it. In every tie, the two thresholds depended on disjoint sets of trace bits, so the family was itself a product.

The table gives the **smallest deficit** \(M-|\mathcal F|\) among retained pairs with exactly \(k\) trace bits affecting both thresholds. The deficit for \(k=0\) was zero in every case.

| \((n,p,q)\) | Bulk sizes \(a\) tested | Exact \(M\) | \(k=1\) deficit | \(k=2\) deficit | \(k=3\) deficit |
|---|---|---:|---:|---:|---:|
| \((35,4,4)\) | 13–18 | 1,876,637,144 | 80,997,488 | 132,110,264 | 178,334,728 |
| \((38,4,5)\) | 13–16 | 11,971,886,980 | 535,220,400 | 858,459,888 | 1,165,700,250 |
| \((43,4,6)\) | 13–16 | 326,760,521,792 | 12,960,435,488 | 21,812,009,648 | 29,320,579,288 |

I computed \(M\) over **all** product splits using Theorem 1.1. At each bulk split, five minimal tables survived on each side. For each of their 25 pairs, I checked the common-one and common-zero bounds on all 36 unordered trace pairs, including equal traces, and counted the family by the integer sum \(\sum_s H(a,u_s)H(b,v_s)\). Discarding dominated tables cannot hide a win: raising a threshold only removes sets.

The best fully shared example in each row is reproducible with \(a=15\), \(b=n-18\), and
\[
u_s=11-|s|,\qquad v_s=\frac{b+q-1}{2}+\mathbf1_{\{|s|\ge2\}}.
\]
Its minimum intersection is exactly \(p\) and its minimum common omission is exactly \(q\) in each case. Thus feasibility was not the obstacle: among the minimal pairs, each additional shared bit increased even the *best* deficit. The three-coordinate hypothesis is ruled out for the tested splits; the unrestricted conjecture is not settled by this computation.
