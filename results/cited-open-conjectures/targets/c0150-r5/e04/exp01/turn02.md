REPORT:
No counterexample occurs among the **80,163,561 nonisomorphic pairs** with a common perfect-matching quotient of order 11 or 12. Within every quotient, \(S_T=\operatorname{ps}(X_T)\) at \(q=3\) modulo \(998244353\) distinguished every expanded tree. The evaluation at \(q=9\) did so independently.

| Tree order | Quotients | Assignments | Canonical codes | Distinct residue pairs, summed within quotients | Nonisomorphic pairs excluded |
|---:|---:|---:|---:|---:|---:|
| 22 | 235 | 120,320 | 54,564 | 54,564 | 8,185,678 |
| 24 | 551 | 564,224 | 246,319 | 246,319 | 71,977,883 |

Deduplication used the tree’s unique perfect matching: the quotient center selects a canonical edge of the expansion, and the unordered pair of rooted codes on its two sides determines the tree. The path quotients gave 272 and 528 codes, respectively, as predicted by identifying assignment strings up to reversal.

The evaluations used the proper-coloring recurrence \(F_T(z)=z\prod_U(S_U-F_U(z))\) over child branches \(U\), with \(S_T=L(F_T)\) and \(L(z^j)=(1-q^j)^{-1}\). All denominators through \(j=24\) were invertible at both points, so a residue mismatch **proves** the stable series differ. No pair required polynomial certification.

Thus the shared all-even forest contribution never forced equality in this range: the contributions from forests with odd components separated every inequivalent assignment. This rules out the hypothesis at these two quotient orders, not at larger orders or between different quotients. Conjecture 2.11 remains open.
