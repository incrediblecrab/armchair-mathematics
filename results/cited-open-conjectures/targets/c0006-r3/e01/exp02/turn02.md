REPORT:
**The five-vertex end repair is impossible at both \((k,N)=(8,23)\) and \((9,26)\).** With all three closing edges free, none of the \(2^{45}\) assignments avoids both a red \(\mathrm{MC}_k\) and a blue \(\mathrm{AP}_4\).

| \((k,N)\) | Increasing \(k\)-tuples tested | Increasing 4-tuples tested | Satisfying assignments |
|---|---:|---:|---:|
| \((8,23)\) | 490,314 | 8,855 | 0 |
| \((9,26)\) | 3,124,550 | 14,950 | 0 |

Each cycle test used the consecutive edges and the closing edge. Each path test on \(a<b<c<d\) used exactly \(ad,bd,bc\). After fixing the other edges and removing redundant clauses, the two instances were **identical** under order-preserving relabelling of the ten end vertices: 107 cycle clauses and 121 path clauses. Both UNSAT refutations were independently checked by reverse unit propagation, with five clause additions each.

This rules out the specified repair at both sizes. It gives **no counterexample to Conjecture 4.13** and no upper bound for unrestricted colourings.
