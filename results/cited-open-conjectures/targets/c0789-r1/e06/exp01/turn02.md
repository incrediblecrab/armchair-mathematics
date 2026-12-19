REPORT:
**No counterexample: the specified \(s=15\) symmetry is impossible even for an unsigned support.** The search fails at the first required size-4 translation orbit, before any signing constraints are needed.

Label the vertices \(8b+x\), with \(x\) in the polynomial basis of \(\mathbb F_2[z]/(z^3+z+1)\). I enumerated all spanning 2-factors \(F\) fixed by translation by \(1\) and Frobenius. At each Frobenius-fixed vertex, both neighbors must be fixed: an order-3 permutation cannot swap two neighbors. Thus \(F\) splits across \(\{0,1,8,9\}\) and its 12-vertex complement. Enumerating unions of edge orbits with degree exactly two gave **3** choices on the first part and **25** on the second. Of the 75 seeds, 3 were translation-fixed. For the other 72, the exact intersection counts were:

| Shared edges between \(F\) and its translate by \(z\) | 0 | 2 | 4 | 8 | 12 |
|---|---:|---:|---:|---:|---:|
| Number of seeds | 12 | **0** | 30 | 24 | 6 |

Such a seed is mandatory. The 105 factors include a translation-fixed factor by parity, and there cannot be two: their two shared edges would be translation-invariant, but every edge orbit has size at least four. Translation by \(1\) fixes exactly nine factors: it fixes the distinguished point and eight edge-points, fixes no pencil block, and the invertible biplane incidence matrix gives equal fixed-point and fixed-block counts. Frobenius therefore permutes the **eight** remaining translation-by-\(1\)-fixed factors. Since \(3\nmid8\), it fixes at least one. That factor is not fixed by translation by \(z\), since \(1,z,z^2\) span the field and the factor is Frobenius-fixed. Its distinct translate must share exactly two edges with it, contradicting the zero entry above.

This excludes the proposed support symmetry without assuming any symmetry of the signs. It does not exclude unrestricted order \(15\) or settle Payne’s conjecture.
