I don’t know a pre-existing counterexample. One exact result narrows the search: **the proposed order-22 resonance between \(K_{1,7}\) and the subdivided \(K_{1,6}\) cannot beat the stated comet bound, regardless of the attachment vertices.** Here are the classical techniques I’d use for each hypothesis.

1. **Redistributed leaves: split by reflection before isolating roots.** When \(\ell\) is even, cut the middle edge, let \(B\) be the adjacency matrix of one half, and let \(e\) select its cut vertex. The even and odd reflection blocks are \(B+ee^\top\) and \(B-ee^\top\). Their difference is positive of rank one, so interlacing gives
   \[
   g=\lambda_{\max}(B+ee^\top)-\lambda_{\max}(B-ee^\top).
   \]
   When \(\ell\) is odd, deleting the middle vertex leaves two identical halves, so interlacing pins \(\lambda_2\) to their common Perron root. These reductions apply to **every** comparison comet as well as the candidate. A Sturm certificate therefore needs only largest-root intervals, with no ambiguity about whether a computed root is really second.

2. **Unequal-radius edge joins: combine the two filters.** Schwenk’s *Almost all trees are cospectral* (1973) is a useful source for rooted-tree characteristic-polynomial recurrences. Cache the pair \((p_H,p_{H-a})\), not just \(p_H\): cospectral trees or different roots of one tree can behave differently under joining. For the spectral-center case where \(\lambda_2\le\min(r_H,r_J)\), Rayleigh–Ritz on the two normalized branch Perron vectors gives the exact screening bound
   \[
   g\ \ge\ \frac{\Delta+\sqrt{\Delta^2+4c^2}}2,\qquad
   \Delta=|r_H-r_J|,\quad c=\alpha_H(a)\alpha_J(b).
   \]
   Thus a strict win below \(U_n\) requires both \(\Delta<U_n\) and \(c^2<U_n(U_n-\Delta)\). The latter is stronger than testing \(c<U_n\) separately, especially when the radius mismatch nearly exhausts the gap budget.

3. **Center-vertex resonance: screen by Perron mass, and generate branches by rooted response.** For branches of common radius \(r\), put \(s=\alpha_H(a)^2+\alpha_J(b)^2\). Compressing to their two unit Perron vectors and the new center vertex gives \(\lambda_1\ge(r+\sqrt{r^2+4s})/2\). Since \(\lambda_2=r\), a gap below \(U_n\) requires \(s<U_n(r+U_n)\). In the order-22 example, **every** vertex of \(K_{1,7}\) has squared Perron coordinate at least \(1/14\), whereas
   \[
   U_{22}(\sqrt7+U_{22})<3/1024<1/14.
   \]
   This rules out the pair without enumerating attachments.

   For a different exact-resonance family, take \(P_7\) rooted at its midpoint and the Dynkin tree \(D_5\) rooted at its unique degree-two vertex. Their orders differ, but their rooted responses \(p_{H-a}/p_H\) agree: writing \(f\) for this response, the branch recurrence gives
   \[
   2f_{P_3,\mathrm{end}}
   =\frac{2(x^2-1)}{x(x^2-2)}
   =f_{P_3,\mathrm{middle}}+\frac1x.
   \]
   These are exactly the branch sums at the two specified roots. Adding the same number of leaves there and then extending each root by an identical pendant path preserves equality of responses at the new tips. Their largest poles are their Perron roots, so this gives unequal-order branches with **provably exact resonance even after handle extension**. It supplies candidates for the mass filter, not evidence that any beats all same-order comets.
