REPORT:

**No counterexample occurs in either two-layer family.** Every aperiodic host under the edge cap was target-free, and adding any single missing edge still left it target-free. The minimum numbers of failed translation orbits were **7** and **9**; neither minimum reflects even one successful repair.

| \((s,k,n)\) | Conjectured value | Edge cap | Admissible offset triples | Minimum failed orbits | Triples attaining minimum |
|---|---:|---:|---:|---:|---:|
| \((4,6,16)\) | 65 | 64 | 40,096 | 7 | 3,264 |
| \((4,7,18)\) | 75 | 74 | 64,512 | 9 | 24,057 |

The exact test searched each host and each one-edge augmentation for a 4-clique whose common neighborhood contains a simple path on \(k\) vertices. It recomputed eligible centers **after** adding the edge, so either endpoint could become a center. Simultaneous translation covers every missing pair from the tested orbit representatives.

Explicit minimizers show what the counts mean. For \(q=8\), take two copies of \(K_8\) joined by the matching \(i\sim i'\). This has 64 edges; all seven nonzero cross-offsets fail. For \(q=9\), take two copies of \(K_9\) with the same matching, then remove the cycle of differences \(\pm1\) from the first layer. This has 72 edges; the deleted cycle gives one failed orbit and the nonzero cross-offsets give eight more. Thus the repair hypothesis is ruled out at both parameter choices, without settling the conjecture for unrestricted hosts.
