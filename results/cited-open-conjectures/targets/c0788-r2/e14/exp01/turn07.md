REPORT:

**The nine-height hypothesis is confirmed by exhaustive computation.** At \(n=18\), no 37-point avoiding set can have a **selected** direction with exactly nine occupied heights and largest row 5, 6, or 7. This rules out the tested family, not a counterexample in another family or at another order.

All 48,620 nine-height supports were covered by 471 affine orbits. The exact score DP pruned only on strict positivity; no full profile had score zero.

| Largest row | Negative-score profile orbits | Left after row tests | Left after refinement |
|---:|---:|---:|---:|
| 5 | 1,290 | 1 | 0 |
| 6 | 120,790 | 466 | 0 |
| 7 | 1,079,866 | 0 | 0 |

For the 467 profiles requiring refinement, all **1,996 parity cases** admitted a cancelling 18-point occupancy by the \(C_9\) lift. Of **13,388 mod-3 cases**, 7,955 violated the necessary closed triple inequality \(3S\le H\le0\). In each of the remaining 5,433, an occupancy had zero height sum and zero horizontal sum modulo 3; writing \(x=r+3t\), the restricted-sum widths forced every \(t\)-sum in \(C_6\), including the one cancelling the horizontal carry. These are counts of refinement cases, not values of \(N\).

No block test was needed. No full set survived for an independent \(N\) recount, and there is **no candidate counterexample** from this search.
