REPORT:

**Three cops suffice under the stated hypothesis.** No finite counterexample survived with 24 vertices, maximum degree eight, and a degree-eight vertex \(h\) for which some \(u\) has degree at least seven in \(R=G-N[h]\).

| \(\deg_R(u)\) | \(|W|\) | Unlabeled \(W\) | \(P_6\)-free | With a one-cop-resistant component | Of those, disconnected |
|---:|---:|---:|---:|---:|---:|
| 7 | 7 | 1,044 | 1,008 | 485 | 58 |
| 8 | 6 | 156 | 155 | 51 | 7 |

Each retained \(W\) had exactly one resistant component \(Q\). With \(h,u\) parked, the robber cannot switch components safely, and the roaming cop can win in any other component. Across both rows there were **477 distinct \(Q\)** up to isomorphism.

For each \(Q\), I tested whether a completion could support indefinite evasion when either guard was allowed to leave and pursue jointly with the roaming cop. An optional edge enabled a cop move only when that edge was present. After a guard departed, **any safe first exit from \(Q\) counted as an immediate robber win**: such an exit must be a private neighbor of the departing guard, since the stationary guard still covers every common neighbor. The test allowed passes and coincident cops. Across the 477 completion tests, 376 provisional SAT models were rejected by 849,165 induced-\(P_6\) blocking clauses. All 477 final instances were unsatisfiable, even with the favorable exit rule.

Thus an order-24, maximum-degree-eight counterexample at \(k=6\) would require **\(\Delta(G-N[h])\le 6\) for every degree-eight vertex \(h\)**. The computation does not exclude that remaining case.
