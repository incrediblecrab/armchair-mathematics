REPORT:

**The exact maximum for the 13-gon is 16,796.** Orbit-quota elimination ruled out all 123,812 labelled seeds in three rounds, without branching. The fixed-ear family attains 16,796, so there is no 13-gon counterexample.

The 58,786 triangulations split into 4,522 rotation orbits. For quotas \(q=2,3,4,5,6\), the respective orbit counts were \(256,1536,2016,672,42\). The quotas sum to 16,796, so any family of size 16,797 must contain a pairwise-intersecting seed of size \(q+1\) in some orbit.

| Round | Unconditional bound before round | Largest seed-conditioned bound | Labelled seeds remaining | Dihedral representatives remaining |
|---:|---:|---:|---:|---:|
| Initial | 20,866 | — | 123,812 | 4,784 |
| 1 | 20,866 | 18,605 | 40,365 | 1,558 |
| 2 | 18,572 | 17,257 | 2,236 | 87 |
| 3 | 16,954 | 16,549 | 0 | 0 |

For each seed \(P\), the calculation retained in each orbit only triangulations sharing a chord with every member of \(P\). It then found the largest pairwise-intersecting subset of those rotations containing no seed eliminated in an earlier round. Summing these orbit maxima bounds **every** hypothetical oversized family containing \(P\); dihedral symmetry reduces the seed tests but imposes no symmetry on the family. In round 3 even the largest such bound, 16,549, was below 16,797. After removing the last seeds, the unconditional bound was exactly 16,796.

Seed-bound trace SHA-256: `8546d3bb4a21735d62c8f5f9ffe5966f5e6fa4799b1015bf835759d242f654d8`. This settles the size for \(n=13\), not uniqueness or the conjecture for all \(n\).
