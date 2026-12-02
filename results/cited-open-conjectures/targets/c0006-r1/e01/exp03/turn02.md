REPORT:

**No counterexample exists in any of the four requested periodic families.** Every colouring \(T[i\bmod p,j-i]\) at the stated parameters has a red ordered \(\mathrm{MC}_k\) or a blue ordered \(\mathrm{AP}_6\).

| \(k\) | \(N\) | Period \(p\) | Red-cycle clauses | Blue-path clauses | Checked RUP additions |
|---:|---:|---:|---:|---:|---:|
| 6 | 28 | 2 | 458 | 479 | 308 |
| 6 | 28 | 3 | 1,246 | 1,077 | 1,603 |
| 7 | 33 | 2 | 505 | 634 | 461 |
| 7 | 33 | 3 | 1,844 | 1,443 | 2,155 |

Each clause came from a concrete increasing vertex tuple. The red check used exactly \(k-1\) increasing red steps plus the red edge joining their endpoints. For \(a<b<c<d<e<f\), the blue check used the path \(a,f,b,e,c,d\), not its reflection. For each instance, the clauses were regenerated from their tuples and a fresh UNSAT refutation was checked by reverse unit propagation.

Period 3 required a larger refutation than period 2 at both thresholds, but neither period admits an avoiding table. **This rules out the tested construction, not Conjecture 4.13:** the computation does not decide either unrestricted Ramsey number.
