REPORT:

No counterexample. Across all 76 eligible odd sizes in \(8193\le n\le8451\), none of the 1,672 periodic cores admitted a tail assignment with \(M_0=M_1=0\). The maximum deficit in this tested family is **exactly 1** at every eligible size.

| Core period | Cores tested | \(M_0\) decodes | \(M_1\) decodes | Both decode |
|---|---:|---:|---:|---:|
| 4 | 304 | 152 | 152 | 0 |
| 6 | 1,368 | 456 | 0 | 0 |

For period 4, the two sets of successful decodings were disjoint. For period 6, \(M_1\) alone excluded every core. The cutoffs ranged from \(K=2048\) to \(2112\). At each decoding step the weight exceeded twice the sum of all smaller weights, so a failed interval test excluded **every** assignment of the remaining tail bits. No completion reached the \(M_2,M_3\) tests.

To attain deficit 1 at each tested \(n\), take the unchanged period-4 profile supported on residues \(0\) and \(n\bmod 4\). Reflection gives \(M_0=0\) because \(n\) is odd; the exhaustive decoding rules out \(M_1=0\). The independent-tail hypothesis is therefore ruled out on the specified range, without deciding the conjecture for unrestricted profiles.
