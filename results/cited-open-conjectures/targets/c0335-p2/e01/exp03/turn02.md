REPORT:

**No reversal occurred.** All 68 eligible irregular cubic seeds had larger distance spectral radius than the complete seed before expansion, and all **272** comparisons remained strictly in that direction after expansion. The eligible seed counts for \(k=6,7,8,9,10\) were \(2,4,9,17,36\), respectively. This rules out the hypothesis for the specified parameters, not for untested seeds or heights.

**Exact certificate.** For each tree, \(Q\) was the quotient of the **full** distance matrix: each internal seed vertex was a singleton, and each seed leaf had one cell per descendant depth, including depth zero. Binary-subtree symmetry makes the distance sums constant within each source cell, so the positive Perron vector of \(Q\) lifts to the full matrix. With \(x=Q^{24}\mathbf1\), define
\[
L(Q)=\min_i\frac{(Qx)_i}{x_i},\qquad U(Q)=\max_i\frac{(Qx)_i}{x_i}.
\]
Integer power iteration and rational comparison certified \(U(Q_C)<L(Q_T)\) in every case. Some comparisons used fewer than 24 powers; further powers only tighten these bounds.

The closest absolute comparison was at \(k=9,\ h=1,\ n=42\), with internal seed edges
\[
01,\ 05,\ 08,\ 12,\ 14,\ 23,\ 56,\ 57.
\]
Attach \(3-\deg_H(v)\) leaves at each \(v\), then give each new leaf two children. The exact bounds were
\[
223.146695\le \rho(C)\le223.146696,\qquad
224.695013\le \rho(T)\le224.695014.
\]
Across all seeds, the minimum absolute gap \(\rho(T)-\rho(C)\) lay in \([1.54831802,1.54831803]\) at \(h=1\), and grew to \([3.036,3.037]\), \([11.960,11.961]\), and \([189.667,189.668]\) at \(h=2,4,8\). The closest *relative* comparison used the same seed at \(h=8\): its radius was between \(0.181451\%\) and \(0.181452\%\) **above** the complete tree’s.
