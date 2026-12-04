REPORT:

Neither `answer_P` nor `answer_notP` was proved. The response correction gives an exact quadratic residual, and the Newtonian potential bound absorbs compressive strain with constant **one**. Together they give a conditional \(H^1\) continuation test with budgets computed from the trial field. The missing step is to produce a trial meeting those budgets for arbitrary admissible data.

**Response and truncation.** Write \(\mathbb P\) for the Leray projection, \(B(a,b)=\mathbb P[(a\cdot\nabla)b]\), \(A=\partial_t-\nu\Delta\), and \(\mathcal R(w)=Aw+B(w,w)-\mathbb Pf\). Use solenoidal trials throughout. For \(r=\mathcal R(w)\), solve
\[
\mathcal L_w z:=Az+B(w,z)+B(z,w)=-r.
\]
On a finite slab starting at \(b\), for smooth Sobolev data this linear problem can be solved without assuming nonlinear continuation. With \(H(t)=e^{\nu t\Delta}\), its integral equation is
\[
z(t)=H(t-b)z_b-\int_b^t H(t-\tau)
   [r+B(w,z)+B(z,w)](\tau)\,d\tau.
\]
Indeed, \(H^m(\mathbb R^3)\) is a multiplication algebra for integer \(m\ge3\), and \(\|H(t)\mathbb P\operatorname{div}F\|_{H^m}\le C(\nu t)^{-1/2}\|F\|_{H^m}\). Thus the Lipschitz constant on \(C_tH^m\) on an interval of length \(\ell\) is at most \(C_m\|w\|_{L^\infty_tH^m}\sqrt{\ell/\nu}\). Choosing this below one and patching intervals constructs \(z\) throughout the trial slab.

Bilinear expansion now gives \(\mathcal R(w+z)=B(z,z)=\mathbb P\operatorname{div}(z\otimes z)\). For an actually used approximation \(\hat z\), set \(d=r+\mathcal L_w\hat z\) and \(W=w+\hat z\). The residual to charge is **\(R=d+B(\hat z,\hat z)\)**. In particular,
\[
\|R\|_{\dot H^{-1}}\le\|d\|_{\dot H^{-1}}+\|\hat z\|_4^2,\qquad
\|R\|_2\le\|d\|_2+\|\hat z\|_\infty\|\nabla\hat z\|_2.
\]
The first bound follows by moving the divergence onto the test function; the second uses \(L^2\) contractivity of \(\mathbb P\). Initial mismatch must also be charged, and strain must be measured for \(W\), not for the untruncated response.

**Potential bound.** At a fixed time let \(S=\operatorname{sym}\nabla W\), \(V=(-\lambda_{\min}(S)-q)_+\), \(q\ge0\), \(K(x,y)=(4\pi|x-y|)^{-1}\), and \(\kappa=\sup_x\int K(x,y)V(y)\,dy<\infty\). Put \(d\mu_n=\mathbf1_{|x|\le n}\min(V,n)\,dx\). By symmetry and \(2|a(x)a(y)|\le a(x)^2+a(y)^2\),
\[
\iint K(x,y)|a(x)a(y)|\,d\mu_n(x)d\mu_n(y)
\le \kappa\int a^2\,d\mu_n.
\]
For real \(\phi\in C_c^\infty\), take \(\psi=K*(\phi\,\mu_n)\) and \(m=\int\phi^2\,d\mu_n\). The fundamental solution identity gives \(m=\int\nabla\phi\cdot\nabla\psi\) and \(\int|\nabla\psi|^2=\int\psi\phi\,d\mu_n\le\kappa m\). The second integration by parts is justified by cutoff: the source is bounded and compactly supported, and at infinity \(\psi=O(|x|^{-1})\), \(\nabla\psi=O(|x|^{-2})\), so the cutoff error is \(O(1/R)\). Cauchy–Schwarz gives \(m^2\le\kappa m\|\nabla\phi\|_2^2\). Cancel when \(m>0\); the zero case is immediate. Taking \(n\uparrow\infty\), then using density and Fatou, gives the componentwise form bound
\[
\int V|e|^2\le\kappa\|\nabla e\|_2^2 .
\]

**Bridge to a strong norm.** Work on the interval of existence of a smooth Sobolev solution \(u\). Set \(e=u-W\), \(E=\|e\|_2^2\), \(D=\|\nabla e\|_2^2\), \(L=\|\Delta e\|_2\), and \(\rho=\|R\|_{\dot H^{-1}}\). Take \(q\ge0\) constant on the trial slab \([b,T]\), with \(\kappa(t)\le\nu/4\). Testing the error equation by \(e\) cancels both transport terms with advected field \(e\); the remaining strain term is \(-\int e^TSe\le qE+\kappa D\). Hence
\[
\tfrac12E'+\nu D\le qE+\kappa D+\rho\sqrt D,\qquad
E'+\nu D\le2qE+2\rho^2/\nu.
\]
The integrating factor \(e^{-2q(t-b)}\) gives \(E(t)\le M\) and \(\int_b^tD\le I\) throughout existence, where
\[
M=e^{2q(T-b)}\left(E(b)+\frac2\nu\int_b^T\rho^2\right),\qquad I=M/\nu.
\]

The key extra step is that **the same form bound applies to each \(\nabla e_i\)**. In the test by \(-\Delta e\), integration by parts turns transport by \(W\) into the right-hand term \(-\sum_i\int(\nabla e_i)^TS\nabla e_i\), bounded by \(qD+\kappa L^2\) since \(\|\nabla^2 e\|_2=L\). The other mixed term costs at most \(C_S\|\nabla W\|_3\sqrt D\,L\) by Hölder and Sobolev. Self-advection costs at most \(\eta L^2\), where
\[
\eta=C_S\|e\|_3\le C(ED)^{1/4};
\]
this uses \(\|\nabla e\|_6\le C_S L\) and interpolation between \(L^2\) and \(L^6\). Thus with \(G=\|R\|_2+C_S\|\nabla W\|_3\sqrt D\),
\[
\tfrac12D'+\nu L^2\le qD+(\kappa+\eta)L^2+GL,\qquad
\int_b^tG^2\le J:=2\int_b^T\|R\|_2^2+
2C_S^2\sup_{[b,T]}\|\nabla W\|_3^2\,I .
\]
In particular, \(J\) does not require the unknown pointwise enstrophy of \(u\).

Suppose the solution already exists through \(c\), where \(b<c<T\). A sufficient test for continuation through \(T\), assuming \(W\) bounded in \(H^1\) there, is that some \(H>0\) satisfies
\[
C^4MH\le(\nu/4)^4,\qquad
\frac I{c-b}+2qI+\frac{2J}{\nu}<H.
\]
Indeed, some \(s\in(b,c)\) has \(D(s)\le I/(c-b)\). While \(D\le H\), the first test gives \(\eta\le\nu/4\); Young’s inequality then gives \(D'+(\nu/2)L^2\le2qD+2G^2/\nu\). Integrating from \(s\) rules out a first hit of \(H\) by the strict second test. This bounds \(u\) in \(H^1\), so the usual local strong continuation theorem applies. This is a conditional PDE argument, not a Lean construction of `NSGlobalSol`.

**Lean status and obstruction.** No submitted file compiled cleanly or received an axiom audit. The exact Lean texts in turns 1, 3, 4, 5 and 6 received no declaration errors for the residual identities, `poisson_duality_step`, `schur_row_bound` (turn 4 version), `absorb_quarter`, `enstrophy_absorb`, `low_slice_of_primitive`, `critical_product_absorption`, `conditional_spend_barrier` (turn 6 version), and `strong_spend_step`. The combined `strong_slab_of_response_budgets` did **not** finish: the derivative of its budget primitive and the final absorption inequality remained unclosed. Independently, every replay failed in the supplied prefix because this pin expects `eLpNorm_mono_ae hfmeas hmajor`.

The line is useful for validating a **particular** trial, but the energy estimate alone cannot guarantee the strong test: under \(e_\lambda(x)=\lambda e(\lambda x)\), \(E_\lambda=\lambda^{-1}E\) tends to zero while \(D_\lambda=\lambda D\) and \(E_\lambda D_\lambda=ED\). No estimate here forces the response residual and the critical product below their thresholds for arbitrary data. Failure of those sufficient tests is not a counterexample either.
