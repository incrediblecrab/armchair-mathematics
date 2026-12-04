REPORT:

Neither `answer_P` nor `answer_notP` is proved. The cutoff leaves a **pressure-independent quadrupole moment** in the annular force. Its first time derivative detects an interior stress derivative, even at a slice where the velocity and all its spatial derivatives vanish on the annulus.

Write \(N(u)=(u\cdot\nabla)u\). Let \(\chi\) equal one on the core and zero outside a larger ball, let \(A\) be the transition annulus, and set \(b=B(\nabla\chi\cdot u)\), \(w=\chi u-b\). Here \(B\) is a fixed linear annular divergence right inverse; its input has mean zero since \(\operatorname{div}u=0\). For a trial pressure \(\pi\), write \(F_\pi=w_t+N(w)-\nu\Delta w+\nabla\pi\). Direct expansion gives
\[
F_{\chi p}-\chi f
=N(w)-\chi N(u)-\nu\bigl(2\nabla\chi\cdot\nabla u+(\Delta\chi)u\bigr)
+\nu\Delta b-B(\nabla\chi\cdot u_t)+p\nabla\chi .
\]
This difference is supported in \(A\).

To isolate the interior pressure, take \(\eta\) supported strictly inside the core and equal to one near the possible singularity. Define the decaying Newtonian potential \(h\) by
\[
-\Delta h=\partial_i\partial_j(\eta u_i u_j).
\]
It is harmonic on \(A\). Since \(u_t\) contains \(-\nabla h\), the explicit contribution of \(h\) to the displayed residual is
\[
L_\chi h=h\nabla\chi+B(\nabla\chi\cdot\nabla h).
\]
This use of \(B\) is legitimate: \(\int\nabla\chi\cdot\nabla h=-\int\chi\Delta h=0\), because \(\chi=1\) near the compactly supported double divergence.

Let \(Q\) be a homogeneous harmonic quadratic. There is a compactly supported solenoidal test field \(\Phi\) in a slightly larger annulus that equals \(\nabla Q\) on \(A\): take \(\Phi=\frac13\operatorname{curl}(\zeta(\nabla Q\times x))\), with \(\zeta=1\) near \(A\). The factor is \(1/3\) because \(\nabla Q\) is divergence-free and homogeneous of degree one. Since \(\operatorname{div}L_\chi h=\Delta(\chi h)-\chi\Delta h\), two integrations by parts give
\[
\int L_\chi h\cdot\Phi
=\int Q\chi\Delta h
=-\int \eta\,u_i u_j\,\partial_i\partial_j Q .
\]
Thus the interior anisotropic stress is detectable by a test that annihilates **every** pressure gradient, independently of the choice of \(B\).

There is also an identity for the **whole residual**, so cancellation need not be guessed:
\[
\boxed{\displaystyle
\int(F_\pi-\chi f)\cdot\Phi
=-\int (w\otimes w):D^2Q-\int\chi f\cdot\nabla Q .}
\]
Indeed, first take \(\pi=\chi p\). By annular support one may replace \(\Phi\) by \(\nabla Q\). The \(w_t\) term vanishes by incompressibility, the Laplacian and pressure terms by harmonicity of \(Q\), and integration by parts in \(N(w)\) gives the stress term. Changing \(\pi\) adds a gradient and hence does not change the pairing. Consequently, a smooth force extension through \(T\) requires a smooth one-sided time jet of \(\int(w\otimes w):D^2Q\).

The first differentiated obstruction is concrete. Take \(Q=(x_1^2+x_2^2-2x_3^2)/2\) and a nonzero \(U=(\partial_2\psi,-\partial_1\psi,0)\) compactly supported where \(\eta=1\) in a ball about the origin. Start a local smooth unforced solution at \(u_\lambda(x,0)=\lambda U(\lambda x)\), \(\lambda\ge1\). At zero, \(w=u_\lambda\), \(D^2Q\,u_\lambda=u_\lambda\), and \(w_t=u_{\lambda,t}\) on the support of \(u_\lambda\). Hence
\[
\left.\frac d{dt}\int(w\otimes w):D^2Q\right|_{0}
=2\int u_\lambda\cdot u_{\lambda,t}
=-2\nu\lambda\|\nabla U\|_2^2 .
\]
The transport and pressure integrals vanish by incompressibility. The same calculation holds for the \(\eta u\otimes u\) moment, so at this slice the entire tested derivative comes from \(L_\chi(\partial_t h)\). Its magnitude grows like \(\lambda\), although the initial energy is \(\lambda^{-1}\|U\|_2^2\), the time-integrated dissipation is bounded by the energy identity, and all initial exterior spatial velocity jets are zero.

These examples are **not** breakdowns. They show why energy and exterior spatial bounds do not supply the missing jet: separation from the core bounds every spatial derivative of \(h\) on \(A\) by \(C_\alpha\|u(t)\|_2^2\), but differentiating once in time tests \(\eta\,\partial_t(u_i u_j)\) instead. A pressure choice cannot remove its quadrupole from the test above. I have neither a one-sided jet estimate at an actual breakdown time nor a proof that such a jet fails there. The pressure-choice shortcut is therefore blocked; the compact-spatial-support reduction remains unproved.
