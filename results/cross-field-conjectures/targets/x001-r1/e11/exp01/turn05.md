REPORT:

**The optimized quadratic coefficient is never positive.** Its maximum is exactly zero for each of the \(3\times3\), \(3\times4\), and \(4\times4\) pinned-core sizes. In fact, the upper bound holds for **any number of pinned and free settings** on the specified rank-one equality face. This rules out the proposed second-order mechanism, not higher-order violations or counterexamples to Eq. (20) elsewhere.

The exact grid computations bounded the normalized score \(\max F_A+\max F_B\) by \(1\) for all \(6{,}105\) slope-list pairs. In \(166\) cases the score provably beat the single-CHSH benchmark, but none crossed \(1\). The following certificate removes the grid restriction entirely.

Write \(d=P\mathbf1\), \(e=P^T\mathbf1\). Substituting pinned signs \(\mathbf1-2f,\mathbf1-2g\) into the classical constraint gives, for every pair of binary cuts,
\[
\|R^Tf\|_1+\|Sg\|_1\le \sum_{ij}P_{ij}|f_i-g_j|.
\]
For arbitrary real pinned slopes \(p_i,q_j\), take the points
\[
A_i=(p_i^2,2p_i,0),\qquad B_j=(1-q_j^2,0,2q_j).
\]
Their cross-distances are **exactly** \(\|A_i-B_j\|=1+p_i^2+q_j^2\). Cut both point lists by the same threshold on their projections onto a unit direction \(\omega\), then integrate over the threshold. For each column \(h\) of \(R\), its zero sum and the triangle inequality bound its integrated contribution below by \(\big|\omega\cdot\sum_i h_iA_i\big|\); the same holds for rows of \(S\). On the right, integration gives the projected cross-distances exactly, even for signed \(P\).

Averaging over the unit sphere uses \(\mathbb E|\omega\cdot v|=\|v\|/2\). Thus, with \(G(h,p)=\sqrt{(h\cdot p^{\circ2})^2+4(h\cdot p)^2}\),
\[
\sum_k G(R_{:k},p)+\sum_\ell G(S_{\ell:},q)
-d\cdot p^{\circ2}-e\cdot q^{\circ2}\le 1.
\]
The left side is precisely the slope objective after optimizing each free unit vector: \(G(h,p)=\max_{b^2+y^2=1}[2y(h\cdot p)-b(h\cdot p^{\circ2})]\). Taking the supremum over slopes gives \(\sup F_A+\sup F_B\le1\), as required.

**Sharpness, not a counterexample:** take
\[
M=\tfrac14\begin{pmatrix}
0&0&1&1\\0&0&1&-1\\1&1&0&0\\1&-1&0&0
\end{pmatrix}
\]
with the first three settings pinned on each side. Every sign vector \(s\) gives \(\|M^Ts\|_1=1\), so \(\beta_C=1\). Zero free biases give \(F_A=F_B=1/2\). At finite tilt, use the same four vectors on both sides: \((63,16)/65,(63,-16)/65,(1,0),(0,1)\). Then \(U^TMV=\operatorname{diag}(63,16)/65\) and \(\|U^TMV\|_F^2=1\) exactly. Splitting the third pinned setting into identical copies with its coefficients divided equally gives the other two core sizes without changing either score.
