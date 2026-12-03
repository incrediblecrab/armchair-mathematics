REPORT:

No counterexample exists in the specified family. Across all **1,771** rooted mask classes for \(0\le k\le24\), all **1,746** noncomparator masks had strictly larger distance spectral radius than the complete tree at the same \(k\). No comparison was unresolved.

For each tree I used its shortest-path distance matrix \(D\) and the positive integer vector \(x=D^{24}\mathbf1\). The minimum and maximum of \((Dx)_i/x_i\) give exact rational bounds on \(\rho\). At both priority spills, these bounds separated the complete tree from every rival:

| Marks \(k\) | Vertices | Rivals | Upper bound on \(\rho(C)\) | Lower bound for every rival |
|---:|---:|---:|---:|---:|
| 9 | 64 | 134 | \(403605171/10^6\) | \(405735973/10^6\) |
| 17 | 80 | 69 | \(548813950/10^6\) | \(550582535/10^6\) |

Over all \(k\), the smallest rival-minus-complete gap lies in \([223291/10^6,\,223292/10^6]\). A rival within that interval has \(k=22\): number the 24 depth-four leaves from left to right and attach two children to every leaf **except 1 and 3**. The complete comparator leaves **23 and 24** unmarked instead.

The branch-spill hypothesis is ruled out for this family. The result supports, but does not prove, the general conjecture.
