REPORT:

No 26-vertex counterexample exists in any of the three tested grid orders. For each slope \(a\), one SAT instance covered all \(\binom{28}{2}=378\) choices of holes. All three instances were UNSAT, and each refutation was checked by reverse unit propagation.

| Slope \(a\) | Forced-blue \(\mathrm{AP}_5\) tuples before deletion | Hole pairs hitting all such tuples | Checked proof additions |
|---:|---:|---:|---:|
| 1 | 16 | 0/378 | 7 |
| 2 | 0 | 378/378 | 5,096 |
| 4 | 0 | 378/378 | 6,589 |

For slope 1, every deletion pair leaves a blue \(\mathrm{AP}_5\) regardless of the free edge colours. For slopes 2 and 4, the refutations used the red-cycle and blue-path constraints together. The red-edge reduction loses no candidate: a red \(\mathrm{MC}_7\) must traverse heights \(1,2,\ldots,7\) and close from 1 to 7, so making every other rising edge red cannot create one.

These three orders are ruled out. Other height-seven orders remain untested; the result is consistent with \(R_{\mathrm{ord}}(\mathrm{MC}_7,\mathrm{AP}_5)=26\) but does not establish it.
