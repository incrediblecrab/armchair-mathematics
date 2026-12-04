REPORT:

No counterexample exists in the specified \(g\)-invariant search at \(n=39\). For both complement sizes, even the total number of holes surviving the witness and orbit tests was below the winning threshold, before testing compatibility between different orbits.

| \(|D|\) | Labelled row triples | Periodic triples discarded | Aperiodic classes tested | Largest surviving pool | Largest exact clique weight | Needed to win |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 286 | 4 | 24 | 103 | 40 | 513 |
| 10 | 660 | 0 | 55 | 558 | 515 | 1,025 |

These clique weights are for holes with at least three witnesses. A family containing a hole with only one or two witnesses is already bounded by \(2^{|D|}\) by the anchor bound.

The 515-hole result has a short exact certificate. In \(\mathbb Z_3\times\mathbb Z_{13}\), let \(C=\mathbb Z_3\times\{2,5,6\}\) and \(D=C\cup\{(2,0)\}\). The maximal holes are \(C\) and the three singletons \(\{(i,0)\}\). Their downward closure has exactly \(2^9+3=515\) members. For the covering shifts, \(D\) covers \(C\) paired with itself; \(D+(i-2,0)\) covers \(C\) paired with \(\{(i,0)\}\); and \(D+(0,-2)\) covers every pair of the singletons, diagonals included. Thus 515 is genuine, but the benchmark for this \(D\) is **1,024**, not 512. The tested construction is ruled out; the general conjecture remains undecided here.
