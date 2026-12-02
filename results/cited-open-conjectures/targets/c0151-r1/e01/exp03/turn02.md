REPORT:

**No counterexample exists in this family.** Let \(d\) be the common diagonal-cell weight, \(t\) the sum of the twelve off-diagonal weights, and \(h=4d+t\). For every choice of positive integer weights and every admissible \(r\ge0\), the exact excess satisfies
\[
\boxed{D_r\le D_0\le-\frac{64d^2+2dt}{9}<0.}
\]
Thus the switched-rook hypothesis is dead; this does not settle (3) for arbitrary graphs.

**Core certificate.** Exact enumeration on the 16 switched cells gives 32 triangles and no \(K_4\). Since each cell is an independent set of positive size, the core has clique number exactly three. Write \(P(X)=\|X_+\|_F^2\), and use the symmetric weighted adjacency \(S=W^{1/2}A_{\rm switched}W^{1/2}\), whose positive eigenvalues are exactly those of the blow-up.

Label rows and columns \(0,1,2,3\), and color each off-diagonal cell \((i,j)\) by \(i\mathbin{\rm XOR}j\). There are three colors and no edges within a color. Rotate the four equal-weight diagonal coordinates by the normalized Hadamard rows \(++++,++--,+-+-,+--+\). Each off-diagonal cell then meets the constant coordinate and exactly one other rotated coordinate, indexed by its color. Deleting the constant coordinate leaves a signed tripartite matrix \(H\): assign each remaining rotated coordinate a color different from the one it meets.

For such an \(H\), \(P(H)\le\tfrac23\|H\|_F^2\). Indeed, if \(\mathcal D\) retains the three diagonal blocks and \(X=H_+\), PSD pinching gives \(3\mathcal D X\succeq X\), hence \(\|\mathcal D X\|_F^2\ge\|X\|_F^2/3\). Now apply Cauchy–Schwarz to \(\|X\|_F^2=\langle H,X-\mathcal D X\rangle\).

Let \(F\) be the squared Frobenius norm on the twelve off-diagonal cells. Their three color masses sum to \(t\), so \(F\le 2t^2/3\). The exact rotated entries give \(\|H\|_F^2=F+2dt\); restoring the deleted coordinate adds \(2dt\) to the squared Frobenius norm. By interlacing, restoration cannot decrease the negative squared eigenvalue sum. Therefore
\[
9P(S)\le 6(F+2dt)+18dt\le4t^2+30dt
=4h^2-64d^2-2dt.
\]

**Join certificate.** Put \(k=r+3\), \(q=1-1/k\), \(c=1/3-1/k\), and \(g=\sqrt{P(S)}<2h/3\). The joined graph has clique number \(k\) and order \(n=kp\). With \(J_a\) the all-ones matrix, the correction
\[
C=\operatorname{diag}(J_h/3,J_p,\ldots,J_p)-J_n/k
\]
is PSD by weighted Cauchy–Schwarz. Add \(C\) to the joined adjacency, and also add the PSD negative part of the core adjacency \(A_0\) on the core block. These additions cannot decrease positive eigenvalue energy. The resulting matrix equals \(q\) everywhere outside the core block, and its core block is \((A_0)_++cJ_h\), of Frobenius norm at most \(g+ch\). Its full squared Frobenius norm therefore gives
\[
D_r\le(g+ch)^2-q^2h^2
=D_0+2ch(g-2h/3)\le D_0.
\]

The three-heavy-cell path does approach equality **in ratio, from below**. Give the three off-diagonal cells of row zero weight \(3L\) and every other cell weight \(3\). Then \(p=3L+13\), and the graph contains a balanced complete \(k\)-partite induced subgraph with parts of size \(3L\). Thus the ratio of \(s^+\) to its proposed upper bound lies between \((3L/(3L+13))^2\) and \(1\), strictly below \(1\). At \(L=1000\), exact characteristic-polynomial root isolation gives \(D_0\in(-204111,-204110)\) and \(D_{100}\in(-493871,-493870)\): the small relative gap is not a sign change.
