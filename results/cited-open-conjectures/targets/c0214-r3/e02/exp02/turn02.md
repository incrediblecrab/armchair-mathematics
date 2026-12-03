REPORT:

**None of the 20 proposed shapes is a counterexample.** Across their filling polynomials \(F(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\), all 862 coefficients of positive degree were strictly positive, and all 20 constant terms were zero. At fixed \((a,w,c)\), increasing the overlap \(q\) **increased** the linear coefficient in all 12 adjacent comparisons.

| \((a,w,c)\) | \([t]F(t)\), \(q=3\) | \(q=4\) | \(q=5\) |
|---|---:|---:|---:|
| (3,6,5) | 993/3233230 | 3709/6126120 | — |
| (3,6,6) | 48413/334639305 | 1511/5290740 | 16909/29099070 |
| (3,8,5) | 174/1956955 | 62017/382444920 | — |
| (3,8,6) | 207217/5019589575 | 3389/44618574 | 96091/669278610 |
| (4,6,5) | 2971/20593188 | 34081/116396280 | — |
| (4,6,6) | 503/7354710 | 12361/89237148 | 33391/116396280 |
| (4,8,5) | 757259/20078358300 | 119684/1673196525 | — |
| (4,8,6) | **1036943/58227239070** | 681407/20078358300 | 443561/6692786100 |

The minimum occurred at \((4,8,6,3)\), for \(\lambda=(15,14,13,12,6,5,4,3,2,1)\) and \(\mu=(7,6,5,4)\). This 53-cell shape had 13,992 order ideals.

For each shape, the computation counted strict chains \(\varnothing=I_0\subsetneq\cdots\subsetneq I_k=P\) of cell ideals. Each such chain gives exactly \(\binom tk\) fillings: choose the \(k\) distinct entries and assign the \(i\)-th smallest to \(I_i\setminus I_{i-1}\). Expanding the resulting binomial sum in exact integer arithmetic gave every coefficient; an independent row-by-row count agreed at \(t=3\) for every shape. The overlap hypothesis is ruled out on the specified grid. This supports, but does not prove, the general conjecture.
