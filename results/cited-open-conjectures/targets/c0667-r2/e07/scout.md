I know of **no certified counterexample from the literature**. The first hypothesis has a useful search term: its trees are **open quipus**. The relevant results I recall concern the largest eigenvalue or the characteristic polynomial, not the gap itself. The excerpt gives no paper date, so I include dates for the named sources.

1. **Subcubic trees on one branch path.** Woo and Neumaier used the open-quipu family in their 2007 work on graphs of bounded spectral radius. For the proposed census, there is an exact reduction to a tridiagonal matrix. Write \(p_a=\chi_{P_a}\), with \(p_0=1\). At any rational threshold \(x>2\), eliminate each pendant path of length \(a\) from \(xI-A\) by subtracting \(p_{a-1}(x)/p_a(x)\) from its attachment vertex’s diagonal. The eliminated block is positive definite, so the number of negative eigenvalues of the remaining spine matrix is **exactly** the number of adjacency eigenvalues above \(x\). This handles unequal arms without a symmetry assumption. Subdivision results comparing spectral radii alone cannot discard a candidate: they do not control \(\lambda_2\).

2. **One dominant rooted branch.** Schwenk’s exchangeable-limb method in *Almost All Trees Are Cospectral* (1973) gives an exact way to deduplicate the search. Two rooted branches with the same pair \((\chi_A,\chi_{A-r})\) are interchangeable at the hub, even if they are not rooted-isomorphic. There is also a cheap one-leaf rejection bound. For \(\rho=\rho(A)>2\) and a unit Perron vector \(u\), compressing the adjacency matrix of \(A^+\) to \(u\) and the new leaf gives
   \[
   g(T)\ \ge\ \rho(A^+)-\rho
   \ \ge\ \frac{\sqrt{\rho^2+4u_r^2}-\rho}{2},
   \qquad u_r^2=\frac{\chi_{A-r}(\rho)}{\chi'_A(\rho)}.
   \]
   Thus for a rational comet gap upper bound \(c>0\), the exact algebraic comparison \(u_r^2>c(\rho+c)\) discards that root for **every** allowed multiset of short branches. Failure of the test means retain it, not that it beats a comet.

3. **Two comets joined at inequivalent sites.** The classical cut-edge characteristic-polynomial identity is better suited here than a symmetry quotient. In particular, put \(q_t=x^kp_t-kx^{k-1}p_{t-1}\), the characteristic polynomial of a \(t\)-vertex path with \(k\) extra leaves at one end. Deleting interior site \(i\) of \(H\) leaves two such components, giving **\(\phi_i=q_iq_{s-1-i}\)** with the stated zero-based indexing. This supplies both site minors in the proposed bridge polynomial without computing any determinants. Square-free factorization **with multiplicities recorded**, followed by Sturm isolation, then distinguishes the two leading eigenvalues without losing modes shared by the detached copies.

These are screening and certification techniques, not evidence that the conjecture is false. A witness still needs a gap upper bound strictly below the gap lower bound for **every** legal comet of its order.
