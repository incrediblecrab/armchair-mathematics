REPORT:

The toroidal heat correction cancels the annular linear residual and preserves the protected interior. It does **not** in general produce a smooth force: even for a compatible Navier–Stokes background, the corrected force can have a jump in the first time derivative of its curl. This rules out repairing the defect by changing pressure. Neither `answer_P` nor `answer_notP` is proved.

**Linear cancellation.** Write \(Rx=e\times x\), \(r=|x|\), and \(L=\partial_r^2+4r^{-1}\partial_r\). Suppose \(d\in L^2(dt\,r^4dr)\) is supported on a fixed radial annulus \(A\) for \(0<t<T\), and extend it by zero in time. Lift it to \(D(y,t)=d(|y|,t)\) on \(\mathbb R^5\); then \(\|D\|_2^2=|S^4|\|d\|_{L^2(dt\,r^4dr)}^2\). The zero-initial-data solution is radial and given by
\[
c(|y|,t)=-\int_0^t \bigl(e^{\nu(t-s)\Delta_5}D(\cdot,s)\bigr)(y)\,ds.
\]
The heat equation for this integral gives \(c_t-\nu Lc=-d\) distributionally, since \(L\) is the five-dimensional radial Laplacian.

Take a smooth radial \(\eta\) that vanishes near the protected interior and equals one on a neighborhood of \(A\). Put \(W=\eta c\,Rx\). For any radial coefficient \(q\), \(\operatorname{div}(qRx)=0\) because \(x\cdot Rx=\operatorname{tr}R=0\), and \(\Delta_3(qRx)=(Lq)Rx\) by the product rule. Consequently
\[
dRx+(\partial_t-\nu\Delta_3)W
=-\nu\big[(\eta''+4\eta'/r)c+2\eta'c_r\big]Rx.
\]
The discarded source term is exactly \((1-\eta)dRx=0\).

**Smoothness through \(T\) on the cutoff transition.** Let \(\delta>0\) be its distance from the source annulus. For the five-dimensional heat kernel \(G_\nu\), Gaussian differentiation and integration give, for \(\tau>0\),
\[
\big\|\mathbf1_{|z|\ge\delta}\partial_\tau^j\partial_z^\alpha
G_\nu(\tau,z)\big\|_{L^2_z}
\le C_{\nu,j,\alpha}\tau^{-5/4-j-|\alpha|/2}
e^{-\delta^2/(16\nu\tau)}.
\]
Indeed each differentiation contributes the indicated parabolic power, and the polynomial in \(z/\sqrt{\nu\tau}\) is absorbed by weakening the Gaussian. Away from \(z=0\) the kernel extended by zero to \(\tau\le0\) is flat at \(\tau=0\). Thus differentiation of the convolution produces no endpoint term. On a neighborhood with separation \(\delta/2\), the displayed bound is bounded on finite time intervals and dominates the differentiated spatial pairing by a constant times \(\|D(\cdot,s)\|_2\), integrable in \(s\in[0,T]\). Dominated convergence gives continuous derivatives of every order across \(T\). In particular the entire linear residual above is smooth there. This argument does not give the same conclusion on \(A\).

**Nonlinear audit.** Write \(N(U)=(U\cdot\nabla)U\) and \(q=\eta c\). The three new terms are exactly
\[
N(U+W)-N(U)
=\underbrace{qRU+q_r(U\cdot x/r)Rx}_{(U\cdot\nabla)W}
+\underbrace{q(DU)[Rx]}_{(W\cdot\nabla)U}
+\underbrace{q^2R^2x}_{N(W)}.
\]
They vanish on the protected interior and are smooth on the transition wherever \(U\) is smooth. On \(A\), even the self-interaction need not be a pressure gradient: its curl is \(- (e\cdot x)(q^2)_r Rx/r\), since \(R^2x=(e\cdot x)e-|e|^2x\). The following example checks that the **sum**, not merely this one term, can fail.

Take \(e=(0,0,1)\), \(T=1\), and \(b\in C_c^\infty((1,2))\) equal to \(r^2\) near \(r=\sqrt2\). Take \(\phi\in C_c^\infty((0,\infty))\) equal to one near \(T\). Set
\[
d=\mathbf1_{t<T}(\nu\phi Lb-\phi'b),\qquad
F=\phi^2 b^2 R^2x .
\]
This \(d\) has the required weighted \(L^2\) norm finite. Before \(T\), its heat correction is exactly \(c=\phi b\); after \(T\), it is the free five-dimensional heat evolution of \(b\).

Before \(T\) choose the background \(U=-\phi bRx\) with zero pressure. Its linear residual is \(dRx\) and its convection is \(F\), so its force is exactly \(F+dRx\). After \(T\), continue \(U\) for a short time from \(-bRx\) with the smooth force \(F\) alone. Only local existence is used here: the projected mild equation is a contraction on a bounded ball of \(C_tH^8_x\) for sufficiently short time, by the \(H^8\) product bound and the heat gradient bound \(C(\nu s)^{-1/2}\). The equation then gives \(C^1_tH^6_x\) regularity up to the right endpoint of the gluing interface, sufficient for the derivatives below. Since \(F(T)=N(U(T))\), the projected equation gives
\[
U_t(T+) = \nu\Delta U(T)=-\nu Lb\,Rx,\qquad U_t(T-)=0 .
\]

Put \(V=U+W\). Near \(r=\sqrt2\) the linear commutator vanishes identically, so with the background pressure the corrected force is \(F+N(V)-N(U)\). It is zero before \(T\). At \(T\), \(V(T)=0\) as a spatial field, hence \(\partial_t N(V)(T+)=0\). Differentiating \(N(U)\) from the right gives \(2\nu bLb\,R^2x\): both \(U(T)\) and \(U_t(T+)\) are toroidal and differentiate radial coefficients to zero. As \(F\) is stationary near \(T\), the jump in the time derivative of the corrected force is therefore
\[
-2\nu bLb\,R^2x=20\nu r^2(x_1,x_2,0)
\qquad\text{near }r=\sqrt2,
\]
where \(L(r^2)=10\). Taking its curl at \(x=(1,0,1)\) gives **\((0,40\nu,0)\)**. Changing the pressure cannot change this jump in \(\partial_t\operatorname{curl}F_{\rm corrected}\).

Thus separated-support smoothing resolves the cutoff commutator, but weighted \(L^2\) control of the dipole coefficient is insufficient for nonlinear gluing, even modulo pressure. A successful use of this correction would need additional matching conditions on the source annulus itself.
