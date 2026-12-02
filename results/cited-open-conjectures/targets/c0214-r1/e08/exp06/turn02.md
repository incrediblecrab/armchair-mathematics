REPORT:

No counterexample occurs in the prescribed ranges. Across all **80 extended shapes**, all **5,536 positive-degree coefficients** of \(\Omega_n(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\) were strictly positive. Every constant term was zero.

The linear coefficient decreased strictly with every extension, starting at \(n=0\). Its exact minimum in each family was:

| Core | \(n\) at minimum | \([t]\Omega_n(t)\) |
|---|---:|---:|
| Seam | 32 | \(67/95722852680\) |
| `011001`, \(k=2\) | 12 | \(158640110022557/4830863491912877218800\) |
| `100110`, \(k=2\) | 12 | \(6059040678333781/164249358725037825439200\) |
| `011001`, \(k=3\) | 12 | \(581206355495/1828436257505138056776\) |
| `100110`, \(k=3\) | 12 | \(15978593387957/45710906437628451419400\) |

For each \(m\)-cell shape, I counted core fillings by their two row-end labels, applied the two-row continuation count, and recovered all coefficients by exact interpolation. An extra evaluation checked the interpolation, and independent sublevel-diagram counts agreed at \(t=2,3\) for every shape. At the smallest linear coefficient (`011001`, \(k=3,n=12\)), these counts were \(\Omega(2)=16063915\) and \(\Omega(3)=13488419964840\).

The extension breaks the periodic tie in favor of `011001` at every tested \(n>0\), but never produces a negative coefficient. This rules out the proposed finite search as a source of counterexamples; it does not settle the general conjecture.
