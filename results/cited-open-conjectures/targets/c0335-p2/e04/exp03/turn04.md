REPORT:

**This family cannot give a counterexample.** For every \(b\ge2\) and \(h\ge1\), the two deletions are isomorphic when \(q=1\), and \(\rho(C)<\rho(T)\) whenever \(2\le q\le b\). This supports the conjecture without settling it for other trees.

All 571 exact numerical comparisons with \(q\ge2\) gave positive gaps. The smallest tested was at \(b=q=2,\ h=7,\ n=637\):
\[
0.396630656\le \rho(T)-\rho(C)\le0.396630659.
\]
At \(h=96\) the certified interval was \([0.399936585,\,0.399936589]\). Thus the cubic data support the predicted limit \(2/5\), but \(2/5\) is **not** a finite-height lower bound.

**An exact certificate at \(n=17\).** Take \(b=q=h=2\): grow the radius-2 cubic ball, extend both frontier vertices in each of two root branches by two children apiece, and delete either a long leaf (\(C\)) or a short leaf (\(T\)). Both trees have maximum degree 3. Delete both leaves to get \(S\). At \(z=117/2\), the distance matrix of \(S\) satisfies \(\max_i(D_S^2\mathbf1)_i/(D_S\mathbf1)_i=56<z\). The scalar Schur complements \(z-w^\top(zI-D_S)^{-1}w\) for \(C,T\), respectively, are
\[
\frac{90041174098852520632253}{16939258123020343519074},
\qquad
\frac{-9909104800919038051315}{16939258123020343519074}.
\]
Their opposite signs certify \(\rho(C)<117/2<\rho(T)\).

**Why the sign holds at every height.** From \(S\), remove the extra leaves in the other \(q-1\) long branches. The remaining core consists of two copies of the same tree \(U\)—a full height-\(h\) \(b\)-ary tree missing one leaf—joined at their roots. All extra leaves attach on one side. Restoring the marked leaf on that same side gives \(C\); restoring it on the opposite side gives \(T\). With no extra leaves, reflection proves the \(q=1\) tie.

Let \(B\) be the core distance matrix and \(K\) its cross-copy block minus its within-copy block. Then \(K_{uv}=1+2\operatorname{depth}(\operatorname{lca}(u,v))\). Factoring this by root-path indicators gives \(K^{-1}=e_re_r^\top+L_U/2\), where \(r\) is the root and \(L_U\) the tree Laplacian.

At \(z=\rho(C)>\rho(B)\), eliminate the core by Schur complement. Only the effective couplings between the marked leaf and the extra leaves change. For attachment parents \(t,p\), the increase from \(C\) to \(T\) is the \(pt\) entry of
\[
K-K(zI+K)^{-1}K=z(I+zK^{-1})^{-1},
\]
because \(B\) acts as \(-K\) on vectors antisymmetric across the central edge. Every entry on the right is strictly positive: \(I+zK^{-1}\) is a connected, strictly diagonally dominant matrix with nonpositive off-diagonals. For \(q\ge2\) at least one coupling therefore increases strictly. The effective matrix for \(C\) has Perron root \(z\); the one for \(T\) has Perron root strictly above \(z\). By the Schur complement, so does \(D(T)\).
