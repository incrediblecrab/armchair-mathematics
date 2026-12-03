REPORT:
**All 81 instances have independently checked UNSAT proofs.** None of the three base graphs admits a valid labeling of weight \(6t+2\) or less.

| \(t\) | Weight tested | Exceptional spoke gaps \(d\) | Verified UNSAT | Certified lower bound |
|---:|---:|---:|---:|---:|
| 3 | 20 | 1–9 | 9/9 | 21 |
| 9 | 56 | 1–27 | 27/27 | 57 |
| 15 | 92 | 1–45 | 45/45 | 93 |

Each CNF was generated from the modular edge definitions. Glucose produced the proofs; a separate checker used MiniSat only for unit propagation to verify the clause additions and the final empty clause against each original CNF. The 81 proofs contain 160,342 clause additions in total. The CNF/proof pairs were saved in `t3.zip`, `t9.zip`, and `t15.zip` under `/tmp/petersen-rup-_iey67k3/`.

The gaps exhaust the possibilities: every spoke has a colored endpoint, so weight \(6t+2\) gives exactly two doubly colored spokes. Rotation and reflection place them at \(0,d\) with \(1\le d\le3t\). Any lighter labeling could be padded to the tested weight without invalidating it.

**No counterexample exists in the base cases.** Combined with the six-block shortening argument in the research log, this establishes the conjectured lower bound \(\widetilde{\gamma}_3(P(6t,t))\ge 6t+3\) for every \(t\equiv3\pmod6\). It does not assert equality.
