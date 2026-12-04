REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained a conditional continuation certificate and an obstruction to making it uniform: **even for genuine forced Galerkin trials, the first linearized transfer from above \(N\) to below \(N/2\) can grow like \(N^{1/4}\) while the trial’s energy and dissipation tend to zero.** This is an obstruction for an individual Duhamel term, not a lower bound for the summed response. The results below are analytic arguments, not Lean declarations.

**Linear response and frequency paths.** Fix a finite interval \(I=[s,b]\), write \(T=b-s\), \(X=L^5(I\times\mathbb R^3)\), and let \(\mathbb P\) be the Leray projection. Put
\[
 B(g,k)(t)=\int_s^t e^{\nu(t-r)\Delta}\mathbb P\operatorname{div}(g\otimes k)(r)\,dr,
 \qquad L_wg=B(w,g)+B(g,w).
\]
For a sharp Fourier Galerkin trial \(w\) with cutoff \(N\), let \(h\) be the free heat evolution of the initial mismatch plus the heat integral of
\[
 \mathbb P f-(\partial_t-\nu\Delta)w-\mathbb P\operatorname{div}(w\otimes w).
\]
With projected initial data, \(h\) is supported in \(\{|\xi|\ge N\}\). The error satisfies \(e=h-L_we-B(e,e)\). Take as first correction the **forced linearized response** \(z=(1+L_w)^{-1}h\).

There is a finite-order way to bound \(z\) without assuming a frequency transfer matrix has norm below one. Let \(C_1\) be the spatial \(L^1\) norm of the operator-valued kernel of \(e^\Delta\mathbb P\operatorname{div}\). For \(m\ge2\), set
\[
 z_m=\sum_{n=0}^{m-1}(-L_w)^nh,\qquad
 U=2C_1\|w\|_\infty\sqrt{\pi T/\nu},\qquad
 \epsilon_m=\|h\|_X\sum_{n=m}^\infty\frac{U^n}{\Gamma(1+n/2)} .
\]
Then \(\|z-z_m\|_X\le\epsilon_m\). Indeed, each application of \(L_w\) is dominated in spatial \(L^5\) by time convolution with \(2C_1\|w\|_\infty(\nu t)^{-1/2}\). The \(n\)-fold convolution has \(L^1(0,T)\) norm \(U^n/\Gamma(1+n/2)\). This proves convergence and inversion; \(\|w\|_\infty\) is finite by the cutoff and the trial’s \(L^\infty_tL^2_x\) bound.

For the dyadic estimate, use smooth inhomogeneous blocks \(Q_j\) at \(\lambda_j=2^j\lambda_0\), with bottom block supported in the ball of radius \(2\lambda_0\) and other blocks in \([\lambda_j/2,2\lambda_j]\). Write \(w_\ell=Q_\ell w\). A step using trial shell \(\ell\) and producing shell \(j\) has \(X\)-operator bound
\[
 A_{j\ell}=
 \begin{cases}
 C\lambda_j\min\{T,(\nu\lambda_j^2)^{-1}\}\|w_\ell\|_\infty,&j>0,\\
 C\lambda_0 T\|w_\ell\|_\infty,&j=0 .
 \end{cases}
\]
For \(j>0\) the localized spatial kernel has \(L^1\) norm at most \(C\lambda_j e^{-c\nu t\lambda_j^2}\), by rescaling the smooth annular multiplier. Integrating gives the bound. For the bottom block use heat contraction, \(L^5\)-boundedness of \(\mathbb P\), and the differentiated low-pass multiplier; there is no spectral gap there.

Fix an output \(j\) with \(b_j=2\lambda_j\le N/2\). The **direct** term obeys the sharper estimate
\[
 \|Q_jL_wh\|_X
 \le C_d\,\frac{\lambda_j^{3/2}}{\sqrt{\nu}}\,
       \|w_{[N-b_j,N]}\|_{L^2_{t,x}}\|h\|_X. \tag{1}
\]
Here the radial restriction on \(w\) is only used in \(L^2\); no sharp ball multiplier on \(L^5\) is needed. The restriction is exact by the triangle inequality for frequencies. Its product with \(h\) lies in \(L^{10/7}_{t,x}\). On an output annulus the spatial \(L^{10/7}\to L^5\) kernel bound is \(C\lambda_j^{5/2}e^{-c\nu t\lambda_j^2}\): one derivative costs \(\lambda_j\) and Bernstein costs \(\lambda_j^{3/2}\). Time Young with the \(L^2_t\) kernel gives (1). For a bottom ball, sum the same estimate over homogeneous subannuli; the factors \(\lambda^{3/2}\) sum geometrically.

For **repeated** transfers let \(\mathcal P_n(j)\) consist of paths with trial labels \(\ell_1,\ldots,\ell_n\) and output labels \(j_1,\ldots,j_n=j\). Retain a path only if there are frequencies \(|\xi_0|\ge N\) and \(\eta_i\in\operatorname{supp}\widehat w_{\ell_i}\) such that \(\xi_i=\xi_{i-1}+\eta_i\) lies in block \(j_i\). Then
\[
\begin{split}
 \|Q_j z\|_X\le {}&
 C_d\,\frac{\lambda_j^{3/2}}{\sqrt{\nu}}\,
       \|w_{[N-b_j,N]}\|_{L^2_{t,x}}\|h\|_X\\
 &+\|h\|_X\sum_{n=2}^{m-1}\ \sum_{\mathcal P_n(j)}
                 \prod_{i=1}^n A_{j_i\ell_i}
 +\|Q_j\|_{5\to5}\epsilon_m . \tag{2}
\end{split}
\]
To see this, insert the smooth partition after each interaction in \(Q_jL_w^nh\). Infeasible terms vanish by Fourier support. Each retained intermediate annulus contributes its own viscous factor. Each path sum is finite since \(|\xi_i|\le b_j+(n-i)N\); no absolute convergence of an infinite shell-path expansion is being assumed. In particular, paths using only trial frequencies \(\le\kappa\) require \(n\kappa\ge N-b_j\). Thus (2) separates the one-step near-cutoff cost from transfers that traverse the gap in multiple steps.

**Continuation test using the quadratic residual.** Let \(K\) be a bilinear bound \(\|B(g,k)\|_X\le K\|g\|_X\|k\|_X\), independent of the interval. One can take \(K=C_{\rm HLS}\nu^{-4/5}\|\operatorname{kernel}(e^\Delta\mathbb P\operatorname{div})\|_{5/4}\): spatial Young gives the time kernel \(t^{-4/5}\), and one-dimensional fractional integration maps \(L^{5/2}\) to \(L^5\).

All quantities in the following test can be bounded from the trial and the finite linear response:
\[
 \begin{aligned}
 V&=\|w+z_m\|_X+\epsilon_m,\\
 D&=\|B(z_m,z_m)\|_X+K\epsilon_m(2\|z_m\|_X+\epsilon_m),\\
 J&=\max\{1,\lceil(4KV)^5\rceil\},\qquad H=2(2^J-1).
 \end{aligned}
\]
An explicit sufficient condition for continuation **through \(b\)** is
\[
                         4KH^2D<1. \tag{3}
\]
In particular, the quantity tested is the actual heat-integrated quadratic residual, not necessarily \(K\|z_m\|_X^2\).

For the proof put \(v_*=w+z\). Divide \(I\) into at most \(J\) slabs on each of which \(\|v_*\|_X\le1/(4K)\). On each slab the same-slab part of \(L_{v_*}\) has norm at most \(1/2\). If \(y=g-L_{v_*}y\) and \(y_i\) denotes its restriction to slab \(i\), absorption gives
\[
 \|y_i\|_X\le 2\|g\|_X+\sum_{j<i}\|y_j\|_X.
\]
Solving successively proves \(\|(1+L_{v_*})^{-1}\|\le H\). Now the remaining correction satisfies
\[
 q=-(1+L_{v_*})^{-1}\big[B(z,z)+B(q,q)\big].
\]
Since \(\|B(z,z)\|_X\le D\), (3) makes this a contraction on the ball of radius \(2HD\) (if \(D=0\), take \(q=0\)). The resulting \(w+z+q\) is a mild solution in \(X\). Starting from smooth data, local mild uniqueness identifies it with the classical solution on their common interval, and the \(L^5_{t,x}\) Serrin criterion excludes a breakdown at or before \(b\).

There is also a restart-window version. On \([a,b]\subset I\), set
\[
 \eta=\|z_m\|_{X([a,b])}+\epsilon_m+2HD,\quad
 S=\sup_{[a,b]}\|w(t)\|_3,\quad
 M=\|u(s)\|_2+\int_I\|f(t)\|_2\,dt+\|w\|_{L^\infty_tL^2_x}.
\]
The energy estimate bounds \(\|u-w\|_{L^\infty_tL^2_x}\) by \(M\). Interpolating on a slice and averaging gives some \(\tau\in[a,b]\) with
\[
 \|u(\tau)\|_3\le S+\left(\frac{M^4\eta^5}{b-a}\right)^{1/9}.
\]
Consequently a restart threshold \(L>S\) is reached if \(M^4\eta^5<(b-a)(L-S)^9\). One explicit all-future threshold is
\[
 L=(4KC_H\nu^{-1/5})^{-1}
       -\int_a^\infty\|\mathbb P f(t)\|_3\,dt .
\]
Here \(C_H=(3C_S^2/8)^{1/5}\), with \(C_S\) the \(\dot H^1\to L^6\) Sobolev constant. Indeed for \(G=e^{\nu t\Delta}|g|\), the heat identity for \(\int G^3\) and Sobolev applied to \(G^{3/2}\) give \(\int_0^\infty\|G\|_9^3\,dt\le 3C_S^2\|g\|_3^3/(8\nu)\). Interpolation with \(\sup_t\|G\|_3\le\|g\|_3\) yields the heat \(L^3_x\to L^5_{t,x}\) bound \(C_H\nu^{-1/5}\). Minkowski gives the same bound for \(L^1_tL^3_x\) forcing. Thus \(\|u(\tau)\|_3<L\) makes the all-future free term smaller than \(1/(4K)\), sufficient for the quadratic mild contraction. The force tail here is finite by `force_slice_pointwise` and \(L^3\)-boundedness of \(\mathbb P\).

**What energy and dissipation miss.** Up to an absolute constant the coefficient in (1) is bounded by
\[
 \left(\frac{\lambda_j}{N}\right)^{3/2}
 \sqrt{\frac N\nu}\,
 \|\nabla w_{[N-b_j,N]}\|_{L^2_{t,x}} .
\]
Energy controls the unweighted dissipation, not the factor \(\sqrt N\) at a fixed output-to-cutoff ratio. The following example shows that the loss is not just from estimating an impossible interaction.

Take \(\nu=1\). Choose real divergence-free Schwartz packets \(W,H_0\) in small Fourier balls about the respective pairs \(\pm p,\pm q\), where
\[
 p=(-7/8,0,0),\qquad q=(17/16,1/16,0).
\]
Use nonnegative symmetric Fourier bumps with polarizations \(\mathbb P(\xi)e_2\) and \(\mathbb P(\xi)e_3\), respectively. The sum \(k=p+q=(3/16,1/16,0)\) lies inside the ball of radius \(1/4\). The symmetrized divergence symbol at the centers, after Leray projection and removal of the factor \(i\), is
\[
 \mathbb P(k)\big[(k\cdot e_2)e_3+(k\cdot e_3)e_2\big]=e_3/16.
\]
For sufficiently small balls its third component stays positive throughout the contributing convolution at \(k\); no other sign pair contributes there. Heat multiplication preserves that sign.

For nonzero \(0\le d\in C_c^\infty(0,1)\), set
\[
 w_N=N^{5/4}d(N^2t)W(Nx),\quad
 u_{0,N}=N H_0(Nx),\quad
 f_N=(\partial_t-\Delta)w_N+\operatorname{div}(w_N\otimes w_N).
\]
These data are admissible. The projected initial datum is zero, and projecting the displayed force gives exactly the Galerkin equation for \(w_N\). Its full projected equation residual vanishes, so the input to the linearized equation is exactly \(h_N=e^{t\Delta}u_{0,N}\). Scaling gives
\[
 \|w_N\|_{L^\infty_tL^2_x}+\|\nabla w_N\|_{L^2_{t,x}}=O(N^{-1/4}),
 \qquad \|f_N\|_{L^1_tL^2_x}=O(1).
\]
On \([0,N^{-2}]\), \(\|h_N\|_X\) is constant in \(N\). But for a rescaled smooth low pass equal to one on the \(N/4\)-ball and supported in the \(N/2\)-ball,
\[
 \|Q_{\rm low}L_{w_N}h_N\|_{X([0,N^{-2}])}=cN^{1/4},\qquad c>0 .
\]
Indeed the output amplitude rescales by \(N^{5/4}\) (one derivative and one time integral), its spacetime \(L^5\) norm gains \(N^{-1}\), and the symbol calculation proves the base norm is nonzero.

Thus the certificate can exploit a measured response or cancellations for a particular trial. The route of forcing its success by bounding each transfer with Galerkin energy and dissipation alone fails already at the direct term. The example varies the data with \(N\) and does not control cancellations in \(z\); it neither demonstrates blowup nor rules out a stronger estimate for the summed response for fixed data.
