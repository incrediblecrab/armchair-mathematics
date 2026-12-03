**Redistributing whole sibling groups cannot produce a counterexample:** the packed complete tree \(C\) satisfies \(\rho(C)\le \rho(T)\) for every tuple in hypothesis 1, for all \(\Delta\ge3\). I do not have a certified counterexample from hypotheses 2 or 3. The classical result of Fischermann et al., *Wiener index versus maximum degree in trees* (2002), concerns the sum of distances, not the spectral radius.

**1. Sibling groups: an exact exclusion.** The useful pre-existing tool is the Graham–Lovász tree distance-matrix inverse (1978). The following is a deduction from it. Write \(L\) for the tree Laplacian, \(\tau_v=2-\deg(v)\), and \(F_T(t)=\tau^\top(tI+L)^{-1}\tau\). The identity
\[
2D^{-1}=-L+\frac{\tau\tau^\top}{n-1}
\]
gives \(F_T(2/\rho(T))=n-1\) by the matrix determinant lemma. Moreover, \(F_T\) is strictly decreasing for \(t>0\).

To compare tuples, use the variational formula
\[
F_T(t)=\max_x\left(2\tau^\top x-t\sum_v x_v^2-\sum_{uv\in E}(x_u-x_v)^2\right).
\]
Fix the root value \(z\) and one branch-root value \(y\). After maximizing over the descendants, the \(b\) child subtrees contribute \((b-a)H_0(y)+aH_1(y)\), where \(H_0,H_1\) are the optimized contributions of an unexpanded and an expanded child, including its edge to \(y\). All other terms in that branch are independent of \(a\). Maximizing over \(y\) therefore gives a branch contribution **convex in \(a\)**: it is a maximum of affine functions. At fixed \(z\), branches add, so moving one unit from a smaller nonzero entry to a larger nonfull entry cannot decrease the sum. Packing and then maximizing over \(z\) gives \(F_C(t)\ge F_T(t)\) for every \(t>0\). Strict decrease at the common threshold \(n-1\) yields \(\rho(C)\le\rho(T)\).

**2. Subdivided cores: an exact certificate without characteristic polynomials.** The cores are unrooted binary tree shapes. Deleting a leaf and suppressing its degree-two parent reverses the proposed growth step, so generation from the three-leaf star is exhaustive. Classical Aho–Hopcroft–Ullman tree coding can deduplicate the shapes by rooting at the center, splitting the central edge when there are two centers. For any surviving candidate, a single rational \(r>0\) with
\[
F_T(2/r)>n-1>F_C(2/r)
\]
certifies \(\rho(T)<r<\rho(C)\). Both tests use exact rational leaf elimination on \(tI+L\).

**3. Perfect binary attachments: an exact check on amplification.** Wiener's edge-cut formula gives a useful invariant: for equal-order trivalent cores \(S,C\), their height-\(h\) expansions satisfy
\[
W(S_h)-W(C_h)=4^h\bigl(W(S)-W(C)\bigr),
\]
where \(W\) sums unordered pair distances. In one expansion round, an old edge side of size \(s\) contains \((s+1)/2\) leaves and grows to \(2s+1\). Thus its cut product becomes \(4s(m-s)+2m+1\), where \(m\) is the order before that round; the new pendant edges contribute equally in both trees. Iteration proves the formula. This rules out a reversal in **mean distance**, not in spectral radius. For the spectral test, identical pendant subtrees share one leaf-elimination calculation per height, so the same rational separator works without constructing the expanded distance matrices.
