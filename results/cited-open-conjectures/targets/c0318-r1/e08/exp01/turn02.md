REPORT:

**No counterexample in this construction.** The exact maximum over all 66 prescribed dissections is **3289**, which is **1573 below** the 12-gon ear-star size of 4862. This rules out the tested hypothesis, not Kalai’s conjecture.

| Root apex \(k\) | Cases | Bare optimum | Best with a length-2 chord | Best with a length-3 chord |
|---:|---:|---:|---:|---:|
| 2 | 16 | 2860 | 3289 | 2288 |
| 3 | 16 | 1716 | 3289 | 1884 |
| 4 | 17 | 1320 | 3124 | 1980 |
| 5 | 17 | 1176 | 3070 | 1884 |

An explicit maximizer is **all triangulations containing \((2,4)\) whose triangle at side \((0,11)\) has apex \(1\), \(2\), or \(10\)**. These classes contribute \(1430+429+1430=3289\); every pair shares \((2,4)\). For \(P=\{(0,2),(2,11),(2,4)\}\), the two eligible ear stars each have 2431 members. A matching of 2002 chord-disjoint pairs forces at least 2002 omissions, giving the sharp upper bound \(429+2431+2431-2002=3289\).

For every case, the computation checked a matching and an equal-size vertex cover, then verified that every pair of selected masks shared a chord. The per-case certificates are in `/tmp/kalai12-root-wbd5kfye.jsonl.gz`; uncompressed SHA-256: `202640292472be54ad3c93b2b3aae069ff8db2c742d009350ce8638ca0b1aaab`.
