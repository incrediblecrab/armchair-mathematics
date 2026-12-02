REPORT:
**No 21-site deletion pattern works for \(q=6,7,8\).** With the linear order fixed at \(0<\cdots<4q-1\) on sites \(0,\ldots,4q-2\), SAT returned UNSAT in all three cases. A separate exact count over all 21-site selections confirmed the result.

| \(q\) | Host sites | Blue ordered \(\mathrm{AP}_7\) in host | 21-site selections | Selections avoiding both targets |
|---:|---:|---:|---:|---:|
| 6 | 23 | 330 | 253 | 0 |
| 7 | 27 | 1,730 | 296,010 | 0 |
| 8 | 31 | 6,547 | 44,352,165 | 0 |

For each increasing seven-tuple \(a<b<c<d<e<f<g\), the computation forbade selecting all seven sites exactly when all six edges of \(a,g,b,f,c,e,d\) had circular distance less than \(q\). Every 21-site selection contained at least one such tuple. The red \(\mathrm{MC}_4\) count is always zero: its four clockwise gaps would each have to be at least \(q\), but they sum to \(4q-1\).

This rules out precisely these three hosts as sources of a counterexample. It does not settle the conjectured value \(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_7)=21\).
