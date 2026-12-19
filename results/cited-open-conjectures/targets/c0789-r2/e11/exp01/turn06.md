REPORT:

No counterexample: at \(s=15\), no directed-factor solution is invariant under the \(C_{15}\) action fixing \(\infty\) and translating \(\mathbb Z_{15}\). By the reduction in the research log, this excludes the remaining transitive case, not unrestricted order \(15\) or Payne’s conjecture.

The integer-profile test alone did **not** give the obstruction. Fixing the Fano parity pattern gave 512 matrices \(H\); imposing \(AA^\top=16I\) left six joint \((H,A)\) types up to permutations and sign normalizations. In a cell with \(n_d(j)n_d(-j)=6\), the six opposite-direction endpoint pairs must have distinct absolute differences avoiding both \(d\) and \(j\). There are only seven distances, so \(d=j\). This eliminated two types and left 705 distance-label representatives for each of the other four. Even after exact single-seed lifting, 330 signatures, normalized independently by row, had a realization for every row.

**Compatibility between two seeds was decisive.** For each of the \(4\cdot705=2{,}820\) label representatives, I selected the six-cross-pair row and one other row, enumerated every seed for those rows, and restored their common residue labels. Both rows had seeds in 1,632 representatives. The four types contributed respectively \(6{,}288,\ 7{,}296,\ 38{,}148,\ 41{,}832\) seed pairs. **Zero of the 93,564 pairs** satisfied the necessary direct-agreement test
\[
\#\{x:q(x)=(T_t p T_t^{-1})(x)\}=1
\qquad\text{for every }t\in\mathbb Z_{15},
\]
where \(T_t\) fixes \(\infty\) and adds \(t\) to finite vertices. Thus no pair even reached the inverse-agreement test, and no candidate remained for a \(242\times242\) incidence Gram certificate.
