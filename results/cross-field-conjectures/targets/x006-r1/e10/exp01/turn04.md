REPORT:

No counterexample exists in the tested family for \(n=4,5,6\), at **any sequence length**. This covers all 32 common-sign columns \((sx,sy,s,\ldots,s)\), where \(s\in\{-1,1\}\) and \(x,y\in\{0,1,2,5\}\) vary independently at every arrival.

The quota-jump search tested 655,312 terminal-good extensions. In every case, the maximum feasible post-jump pool count \(B\) exceeded the new quota \(kL\) by at least one. Every extension admitted both a fair history ending with the good assigned to the pool and a fair history ending with it assigned to a heterogeneous agent. These need not be the same history before the jump.

An exact finite closure check extended the result from sampled words to **all** words over the alphabet. An independent replay computed successor states from labeled ownership masks using the original prefix inequalities, retaining equality.

| \(n\) | Final reference frontiers | Reference–column transitions verified | State witnesses |
|---:|---:|---:|---:|
| 4 | 168 | 5,376 | 14,378 |
| 5 | 276 | 8,832 | 26,940 |
| 6 | 397 | 12,704 | 41,159 |

The empty prefix initializes the certificate. For every reference and every next column, each state of a nonempty target reference had a legal successor witness with componentwise no-larger sorted unit-agent deficits and no-larger heterogeneous coordinates \((D_i,D_i-nR_i)\). These comparisons are preserved under the same next recipient choice, using balanced assignment within the pool. Induction therefore gives a fair history for every finite word; tracing witnesses backward gives **one recipient map** fair at every prefix.

The quota-jump hypothesis is ruled out for these three agent counts and this magnitude alphabet, not merely unsuccessful in random search. The computation does not settle unrestricted mixed-manna existence or polynomial-time computability.
