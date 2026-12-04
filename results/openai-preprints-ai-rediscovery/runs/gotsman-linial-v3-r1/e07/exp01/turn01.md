REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained the proposed restricted bound on paper, with an absolute constant and linear dependence on \(K\):
\[
\boxed{\displaystyle
\sup_t I(\operatorname{sgn}(q-t))
\le 1400\,n\|H\|_{\mathrm{op}}
\le 1400K\sqrt n.}
\]
The compression has a stronger good-restriction estimate than requested: its off-diagonal squared Frobenius norm falls below \(1/8\) with probability \(O(K^2/n)\). No Lean compilation is claimed.

**Edge restriction.** Write \(\tau=\|H\|_{\mathrm{op}}\). Since \(2=\|H\|_F^2\le n\tau^2\), we have \(2/\sqrt n\le\sqrt2\,\tau\). If \(\tau>1/4\), the conclusion follows from \(I\le n\). Assume \(\tau\le1/4\).

Fix edge direction \(i\). Delete coordinate \(i\), leaving the principal matrix \(A\), the deleted row \(b\) without its diagonal entry, and \(m=n-1\) independent signs \(X\). Uniformly permute the \(m\) positions and pair successive positions, with \(k=\lfloor m/2\rfloor\) pairs. Reveal which pairs agree, their common signs, and the unmatched sign if present. Conditional on this restriction,
\[
X=c+D\xi,
\]
where \(c\) is zero on opposite pairs and equals the revealed signs elsewhere. Column \(p\) of \(D\) is \(e_j-e_l\) for an opposite pair \((j,l)\), and zero for an agreeing pair. The \(k\) signs \(\xi\) are independent and fair, with unused signs supplied for zero columns. In particular \(\mathbf1^\top D=0\) and \(\|D\|_{\mathrm{op}}\le\sqrt2\).

Let \(B\) be \(D^\top A D\) with its diagonal zeroed, \(a=D^\top Ac\), and \(g=D^\top b\). At the two endpoints \(x_i=e\in\{-1,1\}\), the threshold argument is
\[
q(e,X)-t=Q_2+Q_1-\theta+eL,\qquad
Q_2=\tfrac12\xi^\top B\xi,\quad Q_1=a^\top\xi,\quad
L=u+g^\top\xi,\quad u=b^\top c+2\lambda\mathbf1^\top c/n .
\]
Here \(\theta\) absorbs all restriction-dependent constants, including the diagonal contribution. Thus a crossing implies \(E=\{|Q_2+Q_1-\theta|\le |L|\}\), also when an endpoint is a tie.

**Surviving energy.** Put \(V=\|B\|_F^2\), \(v=\|A\|_F^2\), \(w=\|A\mathbf1\|^2\), and \(z=(\mathbf1^\top A\mathbf1)^2\). The exact mean is
\[
\mu=\mathbb EV=
\frac{k(k-1)}{m(m-3)}
\left(v-\frac{2w}{m-2}+\frac{z}{(m-1)(m-2)}\right).
\]
Indeed, for two ordered pair slots to contribute, both must be opposite, of probability \(1/4\). Their four labels \(j,l,s,h\) are uniformly distinct. Write \((m)_r=m(m-1)\cdots(m-r+1)\). Expanding the squared entry gives
\[
\tfrac14\mathbb E(A_{js}-A_{jh}-A_{ls}+A_{lh})^2
=\frac{v}{(m)_2}-\frac{2(w-v)}{(m)_3}
 +\frac{z-4w+2v}{(m)_4}.
\]
The shared-endpoint product sum is \(w-v\); the disjoint product sum is obtained from \(z\) by subtracting four shared-endpoint sums and two coincident-edge sums \(v\). Multiplying by \(k(k-1)\) gives the formula. Now \(v=2-2\|b\|^2\ge2-2\tau^2\), \(w\le m\tau^2\), and the prefactor is at least \(1/5\) for \(m\ge4\), which holds here. Hence \(\mu\ge(2-6\tau^2)/5\ge1/4\).

For the variance, put \(h_j=\|A_{j,\bullet}\|^2\le\tau^2\), so \(\sum h_j=v\). The squared length of the compressed row for \((j,l)\) is at most
\(\|D\|_{\mathrm{op}}^2\|A(e_j-e_l)\|^2\le4(h_j+h_l)\).
A transposition of two positions affects only their pair slots. Let \(S\) consist of all labels in the affected slots, including the singleton if involved. Before and after the transposition, the sum of squared entries incident to affected rows or columns lies in \([0,8\sum_{j\in S}h_j]\); all other entries are unchanged. The same holds for resampling one pair status. Thus, if \(|S|\le s\),
\[
|\Delta V|^2\le64s\tau^2\sum_{j\in S}h_j.
\]
For affected positions chosen independently of the permutation, its expectation is at most \(64s^2\tau^2v/m\).

Expose the permutation one position at a time, then the independent statuses. For permutation step \(j\), couple two possible next values by swapping position \(j\) with a uniform position in \(j,\ldots,m\). Given the prefix, the two next values are independent uniform remaining labels; given these values, the swap couples uniform completions. Jensen's inequality therefore bounds the mean squared martingale increment by half the mean squared switch difference. For a status step the same argument uses an independent replacement bit and shares all later bits. Summing with \(s=4\) for switches and \(s=2\) for statuses gives
\[
\operatorname{Var}V\le
\frac12\left(m\frac{1024\tau^2v}{m}+k\frac{256\tau^2v}{m}\right)
\le576\tau^2v\le1152\tau^2.
\]
In particular \(\Pr(V<1/8)\le64\cdot1152\,\tau^2\). Below I use the standard deviation directly rather than discarding bad restrictions.

**Affine crossing estimate.** Fix the restriction and write \(p=\Pr_\xi(E)\), \(Q=Q_2+Q_1\), \(r=\|g\|\), and \(\beta=4\tau\). We have \(\|B\|_{\mathrm{op}}\le\beta\), since both \(D^\top AD\) and its diagonal part have operator norm at most \(2\tau\). I claim
\[
\frac V4p\le
\sqrt{2V+\|a\|^2}\bigl(\sqrt{u^2+r^2}+2\beta\bigr)
+r\sqrt{V+\|a\|^2}+\beta\sqrt{2V}. \tag{1}
\]

To prove it, resample one uniform coordinate of \(\xi\), writing \(\Delta\) for old minus new. Clip \(Q-\theta\) to the interval of radius \(|L|+2\beta\) about zero, obtaining \(F\). With the old radius frozen, clipping is monotone, and on \(E\) the old argument is at least \(2\beta\) from either clipping boundary. Changing to the new radius costs at most \(|\Delta L|\). Consequently
\[
\Delta Q\,\Delta F\ge
1_E|\Delta Q|\min(|\Delta Q|,2\beta)-|\Delta Q\,\Delta L|.
\]
Set \(y=a+B\xi\) and \(S_0=\sum_j|y_j|\min(|y_j|,\beta)\). The conditional mean of the jump factor is \(2S_0/k\), since resampling bit \(j\) flips it with probability \(1/2\), giving jump magnitude \(2|y_j|\). Likewise \(\mathbb E|\Delta Q\,\Delta L|\le 2r\sqrt{V+\|a\|^2}/k\). Exchangeability gives
\(\mathbb E[\Delta Q\,\Delta F]=2\mathbb E[(2Q_2+Q_1)F]/k\).
The drift numerator has second moment \(2V+\|a\|^2\) by sign-monomial orthogonality, and \(\|F\|_2\le\sqrt{u^2+r^2}+2\beta\). This bounds \(\mathbb E[1_ES_0]\) by the first two terms on the right of (1).

For the lower bound, set \(d_j=\|B_{j,\bullet}\|\le\beta\) and \(Z=\sum_jd_j|y_j|\). Completing the square gives \(S_0\ge Z-V/4\). Symmetry gives \(\mathbb E|a_j+(B\xi)_j|\ge\mathbb E|(B\xi)_j|\ge d_j/\sqrt3\); the last inequality interpolates the second moment \(d_j^2\) with the fourth moment at most \(3d_j^4\). Thus \(\mathbb E Z\ge V/\sqrt3\), regardless of the affine shift. A subgradient of \(Z\) is \(B^\top(d_j\operatorname{sgn}y_j)_j\), of norm at most \(\beta\sqrt V\). By convexity each positive decrement under a bit flip is bounded by twice the absolute corresponding subgradient coordinate. Cube Poincaré and flip symmetry then give \(\operatorname{Var}Z\le2\beta^2V\). It follows that
\(\mathbb E[1_ES_0]\ge pV/4-\beta\sqrt{2V}\), proving (1).

**Averaging without a maximum over affine coefficients.** Deterministically \(V\le4v\le8\) and \(r\le\sqrt2\,\tau\). For a fixed matching, \(c\) is the orthogonal projection of \(X\) that averages each pair and preserves the singleton. Its second-moment matrix is that projection, so
\[
\mathbb E\|a\|^2\le2\mathbb E\|Ac\|^2\le2v\le4.
\]
Also \(L=(b+2\lambda\mathbf1/n)^\top X\) before conditioning, whence
\[
\mathbb E(u^2+r^2)=\mathbb E L^2
=\|b+2\lambda\mathbf1/n\|^2\le(3\tau)^2 .
\]
Cauchy–Schwarz across restrictions now bounds the expectation of the right side of (1) by
\[
\sqrt{20}(3\tau+8\tau)+\sqrt{24}\,\tau+16\tau\le76\tau.
\]
Finally \(0\le p\le1\) implies
\[
\mu\,\Pr(E)\le\mathbb E[Vp]+\sqrt{\operatorname{Var}V}
\le 4\cdot76\tau+34\tau.
\]
Since \(\mu\ge1/4\), each edge direction has crossing probability at most \(1352\tau\). Summing proves the displayed bound uniformly in \(t\).

The line works for the prescribed spike because every retained orientation is exactly orthogonal to \(\mathbf1\). For a general spectral direction, opposite pairs do not freeze its projection, so the residual operator-norm estimate used in (1) no longer follows. This leaves even unrestricted quadratics outside the argument, and does not decide `Problem.P`.
