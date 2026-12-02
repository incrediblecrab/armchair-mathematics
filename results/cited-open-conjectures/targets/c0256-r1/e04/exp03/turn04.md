REPORT:

**Zero quotient seeds survive.** A size-321 counterexample with period-32 even indices would require \(|S|=19\) or \(20\), with at least nine even residues in \(S\). The exact maximum for a cube-free \(S\subseteq\mathbb Z_{32}\) with that parity constraint is **15**.

| Even residues in \(S\) | Labeled cube-free even cores | Maximum \(|S|\) | Labeled seeds of size 19 or 20 |
|---|---:|---:|---:|
| 9 | 11 | 15 | 0 |
| 10 | 1 | 14 | 0 |
| 11–16 | 0 | — | 0 |

I enumerated all \(32^3\) ordered generator triples, including repetitions, obtaining 5,448 distinct cube masks. For each cube-free even core, I tested all \(2^{16}\) odd masks, rejecting a mask exactly when its union with the core contained a cube. An independent SAT enumeration also found zero eligible seeds of either target size.

The obstruction is entirely in the even layer: there is no seed on which to test the fiber inequalities, so allowing the odds to break the period arbitrarily cannot help. This excludes the proposed family in \(\mathbb Z_{512}\), not counterexamples with nonperiodic even indices.
