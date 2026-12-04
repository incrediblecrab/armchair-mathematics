REPORT:
**No counterexample.** Both \(h=w\) and \(h\ne w,\ L=R\) extended to valid colorings for every one of the 1,344 oriented words. Neither branch was rejected even once.

| Sectors | Words tested | \(h=w\) feasible | \(h\ne w,\ L=R\) feasible |
|---:|---:|---:|---:|
| 3 | 64 | 64 | 64 |
| 4 | 256 | 256 | 256 |
| 5 | 1,024 | 1,024 | 1,024 |

For each word, the face walks verified a simple plane disk with \(6n+11\) vertices, \(10n+20\) triangular bounded faces, and outer boundary length \(2n\). The SAT encoding imposed no proper-edge clauses. All 2,688 returned colorings were checked directly on the actual open neighborhoods against \(|\varphi(N(v))|\ge\min\{\deg(v),3\}\).

The square-and-fan hypothesis is exhausted for the specified lengths: every tested disk satisfies Conjecture 1.4 in both branches. This does not settle the conjecture in general.
