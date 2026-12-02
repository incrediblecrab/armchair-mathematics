REPORT:
No counterexample occurs in the specified family. Across all **19,084** eligible \((d,\lambda)\), \(L_Q\) was strictly positive, and all **964,354** positive-degree coefficients of \(\Omega_P(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\) were strictly positive. Every constant term was zero.

| \(d\) | Shapes tested | Minimum \(L_P\) | Minimum \(L_P/L_Q\) |
|---:|---:|---:|---:|
| 3 | 8,476 | \(2352743/80313433200\) | \(136863/136891\) |
| 4 | 6,512 | \(28187/956112300\) | \(36553/36560\) |
| 5 | 4,096 | \(134731/4461857400\) | \(36985/36988\) |

Adding the least cell decreased the linear coefficient in 9,386 cases, left it unchanged in 6,250, and increased it in 3,448. The largest relative decrease occurred for \(d=3\), \(\lambda=(10,9,8,7,5,3,1)\): the coefficient retained \(136863/136891\) of its original value. For each \(d\), the minimum \(L_P\) decreased with outer width and occurred at the same endpoint, \(\lambda=(14,13,12,11,10,9,8,7,5,3,1)\).

The computation counted strict containment chains \(c_s\) from \(\mu'=(d+1,d-1,\ldots,1)\) to each \(\lambda\). Sublevel diagrams give \(\Omega_Q(t)=\sum_s c_s\binom{t}{s}\); conditioning on the least cell gives \(\Omega_P(t)=\sum_s c_s\binom{t+1}{s+1}\). Expanding the latter with exact integer arithmetic checked every coefficient, not just the linear term. The proposed sign reversal is therefore **ruled out in this family**. This supports the conjecture but does not settle it outside the tested shapes.
