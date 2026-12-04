REPORT:

The adaptive matching induction works for every fixed number of bounded spikes. I obtained the following **paper bound**, not a Lean proof of `answer_P` or `answer_notP`. If \(H\) is symmetric with zero diagonal, \(\|H\|_F^2=2\), \(\|H\|_{\rm op}\le K/\sqrt n\), \(\|v_h\|_2=1\), and \(|\lambda_h|\le1\), then
\[
\sup_t I\!\left(\operatorname{sgn}\!\left(
\tfrac12 x^\top Hx+\sum_{h=1}^r\lambda_h(v_h^\top x)^2-t
\right)\right)\le C(K,r)\sqrt n.
\]
The spike directions need not be orthogonal or independent of \(H\). The key point is that **total variance controls the induced affine term even when the matchings are adaptive**. A history-by-history bound on that term is unnecessary.

**Delete the tested coordinate.** Fix \(i\), let \(X\) denote the other signs, \(A=H_{-i,-i}\), \(b=H_{-i,i}\), and \(w_h=(v_h)_{-i}\). The two endpoint values are \(q(X)\pm e(X)\), where
\[
q(X)=\tfrac12 X^\top T X+\sum_h\lambda_h v_{hi}^2-t,\qquad
T=A+2\sum_h\lambda_h w_hw_h^\top,\qquad
e(X)=\ell^\top X,\quad \ell=b+2\sum_h\lambda_h v_{hi}w_h .
\]
A crossing implies \(|q|\le |e|\), including ties. By orthogonality of distinct pair products,
\[
\operatorname{Var}(q)=\sum_{j<k}T_{jk}^2\le D_r^2,\qquad
D_r=(\sqrt2+2r)/\sqrt2 .
\]
Also \(\mathbb E e^2=\|\ell\|^2\).

**One conditional round.** At a good history let \(z\) be the remaining \(m\le n\) independent fair signs. Write the quadratic matrix of \(q\), in the convention \(z^\top Tz/2\), as a residual \(R\) plus the unabsorbed spikes. Allow arbitrary affine and constant terms. Assume
\[
\operatorname{diag}R=0,\quad \|R\|_F^2\ge s,\quad
\|R\|_{\rm op}\le\kappa/\sqrt n,\quad
\|w_h\|^2\le L
\]
for each remaining loading. Initially take \((s,\kappa,L)=(1,K,1)\): deleting \(i\) costs at most \(2K^2/n\) in squared Frobenius norm. Here and below take \(n\) sufficiently large in terms of \(K,r\); the small dimensions are handled at the end.

Let \(w,\lambda\) be the next loading and coefficient. Choose an even \(M\ge\max(2,32\kappa^2/s)\). Set aside the \(\lceil\sqrt n\rceil\) largest \(|w_j|\), or all coordinates if fewer. This loses at most \(2\lceil\sqrt n\rceil\kappa^2/n\le s/4\) residual energy, since each row and column has squared norm at most \(\kappa^2/n\). Each remaining \(|w_j|\le\sqrt L\,n^{-1/4}\).

An independent fair bipartition of the remaining indices puts each ordered off-diagonal entry in its left-to-right rectangle with probability \(1/4\). Fix a partition retaining at least \(3s/16\) squared energy there. Sort each side by signed loading, batch in groups of \(M\), and discard the incomplete batches. This costs at most \(2M\kappa^2/n\le s/32\). Denote the resulting rectangle by \(C\), and let \(P_L,P_R\) project off its batch means. Then
\[
\|P_L C P_R\|_F^2\ge 3s/16-s/32-\kappa^2/M\ge s/8 .
\]
Indeed, the two discarded projection spaces have total rank at most \(n/M\); projecting away rank \(a\) loses at most \(a\|C\|_{\rm op}^2\), and \(\|C\|_{\rm op}\le\kappa/\sqrt n\).

Match uniformly within each batch. The pair-difference matrix has a column \(e_j-e_k\) per pair. Its expected product with its transpose on each batch is \(M/(M-1)\) times the mean-removing projection: the diagonal is one and each off-diagonal expectation is \(-1/(M-1)\). Independence of the two matchings thus gives a choice with
\[
\|D_L^\top C D_R\|_F^2\ge s/8 .
\]
Fix that choice **before seeing any of the current signs**. Embed the columns on their original coordinates and write \(D_0=[D_L\ D_R]\). On each side the batch widths sum to at most \(2\sqrt L\,n^{-1/4}\) by sorting. Each batch contributes at most \(M/2\) times its squared width, so
\[
\|D_0^\top w\|^2\le\beta:=4ML/\sqrt n .
\]

Form \(U=R+2\lambda ww^\top\), **without** the later spikes. Its compressed cross rectangle \(F=D_L^\top U D_R\) differs from the residual rectangle by Frobenius norm at most
\(2\|D_L^\top w\|\|D_R^\top w\|\le\beta\).
Taking \(n\) large enough that \(\beta\le\sqrt{s/8}/2\) gives
\[
S:=\|F\|_F^2\ge s/32,\qquad
\|D_0^\top U D_0\|_{\rm op}\le\Gamma/\sqrt n,\qquad
\Gamma=2\kappa+8ML .
\]
The operator bound uses \(\|D_0\|_{\rm op}\le\sqrt2\).

Reveal unmatched signs, pair statuses, and the signs of agreeing pairs. The opposite-pair indicators \(\sigma\) are independent fair bits. Conditional on what was revealed, \(z=c+D\xi\), where \(D\) retains the opposite-pair columns of \(D_0\) and \(\xi\) consists of independent fair orientations. The surviving squared cross energy is \(W=\sum_{jk}F_{jk}^2\sigma_j\sigma_k\), with \(j,k\) on different sides. It has mean \(S/4\). Writing \(a_{jk}=F_{jk}^2\) and expanding each bit as \((1+\varepsilon)/2\) gives the exact variance
\[
16\operatorname{Var}(W)
=\sum_j\Big(\sum_k a_{jk}\Big)^2
 +\sum_k\Big(\sum_j a_{jk}\Big)^2
 +\sum_{jk}a_{jk}^2 .
\]
The three terms come from orthogonal left singleton, right singleton, and pair characters. Every row and column mass is at most \(\Gamma^2/n\) by the operator bound. Thus Chebyshev gives
\[
\Pr(W<S/8\mid\text{old history})
 \le \frac{12\Gamma^2}{nS}\le\frac{384\Gamma^2}{ns}.
\]

On success take \(R'=\operatorname{offdiag}(D^\top U D)\), absorbing the diagonal into the constant. Its squared Frobenius norm is at least \(2W\ge S/4\ge s/128\). Removing the diagonal at most doubles the operator bound. Each later spike still has loading \(D^\top w_h\), of squared norm at most \(2L\); all terms involving \(c\) are affine or constant. This proves the induction with deterministic update
\[
(s',\kappa',L')=(s/128,\,2\Gamma,\,2L).
\]
Stop a branch on its first failure. Since all parameters in these \(r\) rounds depend only on \(K,r\), all the large-\(n\) requirements hold simultaneously beyond some \(N(K,r)\). The probability of a failed branch for this tested edge is at most \(\Delta/n\), where \(\Delta=\sum_{h<r}384\Gamma_h^2/s_h\).

**Moment tracking at the leaves.** Let \(G\) be final success. On good leaves write
\[
q=\xi^\top B\xi/2+a^\top\xi-\theta,\qquad e=u+g^\top\xi,\qquad V=\|B\|_F^2 .
\]
Then \(V\ge s_r\), \(\operatorname{diag}B=0\), and \(\|B\|_{\rm op}\le\kappa_r/\sqrt n\). Since the leaf orientations are fresh signs, the conditional variance of \(q\) is exactly \(V/2+\|a\|^2\). The edge increment remains affine on *every* leaf, including stopped leaves. Consequently
\[
\mathbb E[\mathbf1_G(V/2+\|a\|^2)]\le\operatorname{Var}(q)\le D_r^2,\qquad
\mathbb E[u^2+\|g\|^2]=\mathbb E e^2=\|\ell\|^2 .
\]
The first inequality is total variance over the leaf partition; the second identity is total expectation. Neither needs independence between the good event, the affine coefficients, and the retained matrix.

**Final wedge.** For completeness, on a good leaf set \(p=\Pr_\xi(|q|\le|e|)\), \(\eta=\kappa_r/\sqrt n\), and \(y=a+B\xi\). Clip \(q\) to the interval of radius \(|e|+2\eta\), calling the result \(J\). Under flip \(j\), \(y_j\) is unchanged and \(q-q^{\oplus j}=2\xi_j y_j\). With the clipping radius held fixed, the clipped difference has the same weak sign as this jump. On \(|q|\le |e|\) its magnitude is at least \(2\min(|y_j|,\eta)\), since \(q\) is at least \(2\eta\) from either clipping boundary. Changing to the flipped radius costs at most \(2|g_j|\). Using
\(\mathbb E[\xi_j y_j J]=\mathbb E[\xi_j y_j(J-J^{\oplus j})]/2\), summing and applying Cauchy–Schwarz gives
\[
\mathbb E\!\left[\mathbf1_{|q|\le|e|}\sum_j |y_j|\min(|y_j|,\eta)\right]
\le \sqrt{2V+\|a\|^2}\big(\sqrt{u^2+\|g\|^2}+2\eta\big)
 +\|g\|\sqrt{V+\|a\|^2}.
\]
Here \(\mathbb E(\sum_j\xi_j y_j)^2=2V+\|a\|^2\) and \(\mathbb E\sum_j y_j^2=V+\|a\|^2\).

For row norms \(d_j=\|B_{j,:}\|\le\eta\), put \(Z=\sum_j d_j|y_j|\). The sum on the left is pointwise at least \(Z-V/4\), by \(t\min(t,\eta)\ge d_jt-d_j^2/4\) for \(t\ge0\). Symmetry gives \(\mathbb E|y_j|\ge\mathbb E|(B\xi)_j|\ge d_j/\sqrt3\): the latter follows by interpolating the first and fourth moments using the second moment \(d_j^2\) and fourth moment at most \(3d_j^4\). Thus \(\mathbb E Z\ge V/\sqrt3\).

Also \(\operatorname{Var}Z\le2\eta^2V\). Indeed, the convex extension of \(Z\) has at each vertex a subgradient \(b=B^\top(d_j\operatorname{sgn}(y_j))_j\) of norm at most \(\eta\sqrt V\). Hence \((Z-Z^{\oplus j})_+\le2|b_j|\). Cube flip Poincaré bounds the variance by one quarter of the summed squared flip differences (by Walsh expansion); flip symmetry turns this into one half of the summed squared positive parts. These estimates lower-bound the left side of the clipping inequality by \(Vp/4-\eta\sqrt{2V}\).

Now average that inequality on \(G\). The moment tracking and Cauchy–Schwarz give
\[
\frac{s_r}{4}\mathbb E[\mathbf1_G p]
\le D_r\big((2+\sqrt2)\|\ell\|+6\kappa_r/\sqrt n\big).
\]
Adding \(\Delta/n\) accounts for all stopped branches. Finally,
\[
\sum_i\|\ell_i\|
\le n\|H\|_{\rm op}
 +2\sum_h |\lambda_h|\sum_i |v_{hi}|\,\|(v_h)_{-i}\|
\le (K+2r)\sqrt n .
\]
Summing the edge bounds proves the claimed result for \(n\ge N(K,r)\); below that threshold use \(I\le n\le\sqrt{N(K,r)}\sqrt n\).

This closes the proposed fixed-\(r\) induction on paper. It does **not** close the original question: the retained-energy guarantee decays by a factor of \(128\) per round, and the argument requires a residual with nonvanishing Frobenius energy and \(O_K(n^{-1/2})\) operator norm at the start. It gives neither a uniform estimate for unrestricted quadratics nor a bound for higher degrees. No new Lean lemma was compiled.
