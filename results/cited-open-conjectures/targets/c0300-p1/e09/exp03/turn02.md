REPORT:
No counterexample. All 36 period-two split rules produced planar, triangle-free, subcubic graphs at each length. Every repaired graph admitted an exact independent-set distribution with minimum vertex marginal **strictly greater than \(3/8\)**.

| \(m\) | At least one parity uses an edge (27 rules) | Both parities use two-edge paths (9 rules) | Largest \(\chi_f\) |
|---|---:|---:|---:|
| 9 | \(2/5\) | \(15/38\) | \(38/15\) |
| 12 | \(2/5\) | \(21/53\) | \(53/21\) |

The two middle columns are **optimal** minimum marginals. For every entry, a rational unit flow through compatible cell masks certified the lower bound: flow conservation and vertex coverage were checked in integer arithmetic, and each flow path selects an independent set. For the 27 rules attaining \(2/5\), the pentagon \(a_1b_1a_2b_2c_1a_1\) gives the matching upper bound, since any independent set meets it at most twice. For the nine all-two-edge rules, unit weights suffice: the exact cell recurrence gave \((n,\alpha)=(38,15)\) and \((53,21)\), so no minimum marginal can exceed \(\alpha/n\).

The choice of incidence pairing did not change the optimum at either length. The unrepaired strips had positive unit-weight excess \(3n-8\alpha=6,9\), but had degree four. After repair, even the closest case cleared \(3/8\) by \(15/38-3/8=3/152\). Thus the split-strip hypothesis is **ruled out for all 72 tested cases**, including arbitrary nonnegative vertex weights; this does not settle the general fractional conjecture.
