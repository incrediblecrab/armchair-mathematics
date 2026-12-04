REPORT:
I obtained the proposed restricted bound on paper: if \(q=\sum_{j<k}a_{jk}x_jx_k\) has variance one and \(A\) is the symmetric matrix with off-diagonal entries \(a_{jk}\) and zero diagonal, then
\[
\sup_t I(\operatorname{sgn}(q-t))\le 24n\|A\|_{\mathrm{op}}.
\]
Thus \(C_K=24K\) works under the operator-norm hypothesis alone. The key is to estimate the wedges directly with the exchangeable pair, crediting large jumps partially rather than discarding them. This does not settle `answer_P` or `answer_notP`, and I have no Lean proof of either.

**Exchangeable-pair calculation.** Write \(T=\|A\|_{\mathrm{op}}\). If \(T\ge 1/2\), the result follows from \(I\le n\). Otherwise fix \(i\), let \(H\) be the principal matrix deleting \(i\), let \(b\) be the deleted row without its diagonal entry, and let \(X\) be the vector of the \(m=n-1\) remaining bits. Put
\[
Q=\tfrac12X^\top H X,\quad L=b^\top X,\quad y=HX,\quad
r=\|b\|_2,\quad \sigma^2=\operatorname{Var}Q=1-r^2,\quad
V=\|H\|_F^2=2\sigma^2.
\]
Here \(r,\|H\|_{\mathrm{op}}\le T\), so \(\sigma>\sqrt3/2\). A crossing in coordinate \(i\) implies \(E=\{|Q-t|\le |L|\}\), including the possible endpoint ties.

Resample a uniform coordinate \(J\) to get \(X'\), and denote old minus new by \(\Delta\). Then
\[
(\Delta Q,\Delta L)=(X_J-X'_J)(y_J,b_J),\qquad
\mathbb E[(\Delta Q,\Delta L)\mid X]=(2Q,L)/m .
\]
For \(W=(Q/\sigma,L/r)\), when \(r>0\), the conditional second-moment matrix is
\[
\frac m2\mathbb E[\Delta W\Delta W^\top\mid X]
=\begin{pmatrix}
\|y\|^2/\sigma^2 & b^\top y/(\sigma r)\\
b^\top y/(\sigma r)&1
\end{pmatrix}.
\]
It has mean \(\operatorname{diag}(2,1)\). The upper-left entry has variance at most \(4T^2/\sigma^2\), since
\(\operatorname{Var}\|y\|^2=4\sum_{j<k}(H^2)_{jk}^2\le 2T^2V\). The off-diagonal entry has variance \(\|Hb\|^2/(\sigma r)^2\le T^2/\sigma^2\).

Writing \(u_j=\|H_{j,\bullet}\|_2\), for \(k=3,4\) the jump moments satisfy
\[
m\mathbb E\|\Delta W\|^k
\lesssim_k (T/\sigma)^{k-2}+(\|b\|_\infty/r)^{k-2}.
\]
Indeed, resampling flips the selected bit with probability \(1/2\); \(\mathbb E y_j^4\le 3u_j^4\) and hence \(\mathbb E|y_j|^3\le\sqrt3u_j^3\). Sum over \(j\) using \(u_j\le T\) and \(\sum_j u_j^2=V\). Under all three stated hypotheses the scaled third and fourth moments are therefore \(O_K(n^{-1/2})\) and \(O_K(n^{-1})\). The third-moment estimate alone is not a wedge bound: a smooth Taylor remainder also carries a derivative norm that grows when smoothing an indicator.

**Direct wedge estimate.** Let \(F(Q,L)\) be \(Q-t\) clipped to the interval \([-|L|-2T,|L|+2T]\). With \(L\) frozen, clipping is nondecreasing. On \(E\), the starting point is at least \(2T\) from both clipping boundaries, so a jump retains at least \(\min(|\Delta Q|,2T)\) of its length. Changing \(L\) to \(L'\) changes the clipped value by at most \(|\Delta L|\). Consequently
\[
\Delta Q\,\Delta F\ge
1_E|\Delta Q|\min(|\Delta Q|,2T)-|\Delta Q\,\Delta L|.
\]
Set \(S=\sum_j |y_j|\min(|y_j|,T)\). The conditional expectation of the jump factor multiplying \(1_E\) is \(2S/m\). Also
\[
\mathbb E|\Delta Q\,\Delta L|
=\frac2m\sum_j |b_j|\mathbb E|y_j|
\le \frac2m r\sqrt V.
\]
By exchangeability and regression, \(\mathbb E[\Delta Q\,\Delta F]=4\mathbb E[QF]/m\). Since \(|F|\le |L|+2T\), this gives
\[
\mathbb E[1_E S]\le 2\sigma(r+2T)+r\sqrt V. \tag{1}
\]

To lower-bound the left side without assuming \(S\) independent of \(E\), put \(Z=\sum_j u_j|y_j|\). For \(a\ge0\),
\[
a\min(a,T)\ge u_j a-u_j^2/4:
\]
below \(T\) this is a completed square, and above \(T\) it follows from \(u_j\le T\). Thus \(S\ge Z-V/4\). Hölder gives \((\mathbb E y_j^2)^{3/2}\le\mathbb E|y_j|\,(\mathbb E y_j^4)^{1/2}\), so \(\mathbb E Z\ge V/\sqrt3\ge V/2\).

The needed fluctuation estimate is \(\operatorname{Var}Z\le 2T^2V\). Indeed, as a convex function of \(X\), \(Z\) has a subgradient
\(g=H^\top(u_j\operatorname{sgn}y_j)_j\) with \(\|g\|_2\le T\sqrt V\). The subgradient inequality gives \((Z(X)-Z(X^{\oplus j}))_+\le2|g_j(X)|\). Cube Poincaré and flip symmetry now give
\[
\operatorname{Var}Z
\le \tfrac14\sum_j\mathbb E(Z(X)-Z(X^{\oplus j}))^2
=\tfrac12\sum_j\mathbb E(Z(X)-Z(X^{\oplus j}))_+^2
\le 2T^2V .
\]
Cauchy–Schwarz therefore yields \(\mathbb E[1_E S]\ge (V/4)\Pr(E)-T\sqrt{2V}\).

Combining this with (1), substituting \(V=2\sigma^2\) and \(r\le T\), gives
\[
(V/4)\Pr(E)\le 2\sigma(r+2T)+r\sqrt V+T\sqrt{2V}
\le 10\sigma T.
\]
Hence \(\Pr(E)\le20T/\sigma\le24T\), uniformly in \(t\). Summing over \(i\) proves the restricted claim. It also bounds the additive Gaussian approximation error on either wedge by \(O_K(n^{-1/2})\): each actual wedge is contained in \(E\), and the matching independent Gaussian pair gives the whole strip mass at most \(2r/(\pi\sigma)\).

The limitation is the operator norm itself. Even the variance-one quadratic with all coefficients equal has \(T=(n-1)/\sqrt{\binom n2}\), bounded away from zero. The estimate then gives only order \(n\), so this argument does not cover all quadratics, let alone all degrees.
