REPORT: The two resonance conditions are compatible near a nondegenerate maximal ring. I obtain a **convergent real-analytic local steady Euler core** with \(M=1\), \(k=2\), \(j=-1\), and pattern speed \(b=1/2\). On every sufficiently close regular torus it satisfies
\[
2\Omega-\omega=1,\qquad 2C_{\rm mer}=2\pi(1-L),
\]
and its vorticity annihilates the resonant phase. This is a local Euler result, not a proof of `answer_P` or `answer_notP`. In particular, it does not construct a wave with nonzero normal velocity.

**Reduction.** In cylindrical coordinates, write
\[
U_r=-\psi_z/r,\qquad U_z=\psi_r/r,\qquad U_\theta=L(\psi)/r,
\qquad \Delta_*\psi=\psi_{rr}+\psi_{zz}-\psi_r/r.
\]
Here \(\partial_\theta=r e_\theta\). The equation to impose is
\[
\Delta_*\psi=(br^2-L)L'. \tag{1}
\]
Indeed, the meridional curl components are \(L'\) times those of \(U\), and the azimuthal curl component is \(-\Delta_*\psi/r\). Thus (1) gives
\[
\zeta=L'(U-b\partial_\theta).
\]
Also \(U\times\partial_\theta=-\nabla\psi\), so \(U\times\zeta=b\nabla L\). Hence \(U\) is divergence-free and solves steady Euler with pressure \(bL-|U|^2/2\).

**Flux coordinates.** Set \(\sigma=j/k=-1/2=b-1\). Use conjugate coordinates \(Z=q e^{i\alpha}\), \(V=q e^{-i\alpha}\), treated as independent variables in power series. For a small positive parameter \(\epsilon\), seek the physical coordinates and stream function in the form
\[
(r-1)+iz=\epsilon e^h Z,\qquad
(r-1)-iz=\epsilon e^h V,\qquad
\psi=\epsilon^2 ZV/2.
\]
The unknown is \(h(Z,V)\). Write \(D_1=Z\partial_Z,\ D_2=V\partial_V\), \(a=D_1h,\ c=D_2h,\ d=1+a+c,\ H=e^{2h}d\). Let \(P_0\) retain monomials with equal powers of \(Z,V\); this is averaging in \(\alpha\).

The physical polar radius about \((r,z)=(1,0)\) is \(g=\epsilon q e^h\), so \(g_q=\epsilon e^h d\) and \(g_\alpha/g=i(a-c)\). On a regular level of \(\psi\) these give
\[
\frac{d\ell}{|\nabla\psi|}=H\,d\alpha,\qquad
\frac{|\nabla\psi|}{r}\,d\ell
=2\psi\frac{1-(a-c)^2}{rd}\,d\alpha .
\]
Consequently define
\[
S=P_0\!\left[\frac{1-(a-c)^2}{rd}\right],\qquad
L=1+\frac{2\psi S}{\sigma}.
\]
This imposes the Stokes identity exactly: \(C_{\rm mer}/(2\pi)=2\psi S=\sigma(L-1)\). Since \(S\) is diagonal,
\[
L'=\frac{2}{\sigma}(1+D_1)S.
\]
The remaining period condition is
\[
\mathcal T=P_0[H(br-L/r)]-\sigma=0. \tag{2}
\]
In fact the meridional period is \(T=2\pi P_0[rH]\), and the azimuthal advance in that period is \(2\pi L P_0[H/r]\). Thus (2) is precisely \(b=\Omega+\sigma\omega\), with \(\omega=2\pi/T\).

**Convergence, not just jet cancellation.** Put \(G=\Delta_*\psi-(br^2-L)L'\). I solve the square system
\[
\mathcal T=0,\qquad (1-P_0)G=0 \tag{3}
\]
by a Banach-space implicit function argument. The choice of norms matters: division by \((i+1)(j+1)\) does not gain two full derivatives on monomials near \(j=0\).

For \(f=\sum f_{ij}Z^iV^j\), write \(m_n(f)=\max_{i+j=n}|f_{ij}|/\binom ni\). Use the three series spaces with norms
\[
\|f\|_A=\sum_n m_n(f),\quad
\|f\|_X=\sum_n(n+1)m_n(f),\quad
\|f\|_Y=\sum_n\max_{i+j=n}
\frac{(n+1)|f_{ij}|}{(i+1)(j+1)\binom ni}.
\]
These are Banach spaces, and series in \(X\) converge for \(|Z|+|V|<1\). The unknown lies in \(X\); the outputs of (3) lie in \(P_0 A\) and \((1-P_0)Y\).

Here are the product estimates needed for that assertion. Vandermonde convolution makes \(A\) a Banach algebra. Multiplication \(A\times Y\to Y\) is also bounded: for homogeneous input degrees \(p,q\), set \(n=p+q\) and distribute the \(i\) copies of \(Z\) uniformly among \(n\) positions. If the degree-\(q\) factor gets indices \(u,v\), the convolution average of \((u+1)(v+1)\) is
\[
1+q+\frac{q(q-1)}{n(n-1)}ij
\ \le\ \frac{q+1}{n+1}(i+1)(j+1).
\]
The inequality follows because \(q(q-1)/(q+1)\) is nondecreasing for integer \(q\ge0\); degrees \(n<2\) are immediate. This gives the stated multiplier bound after summation.

We have \(D_1,D_2:X\to A\), \(D_1D_2:X\to Y\), and \(D_1:P_0 A\to Y\), directly from the weights. The only other estimates needed are
\[
(f,g)\longmapsto (D_2 f)D_1^2g,\quad (D_1 f)D_2^2g
\quad:\quad X\times X\longrightarrow Y.
\]
For the first one the convolution average of the derivative factors is
\[
\frac{pq\,ji}{n(n-1)}
+\frac{pq(q-1)\,ji(i-1)}{n(n-1)(n-2)}.
\]
Indeed these terms count, respectively, one \(V\) in the first factor and one or two distinct \(Z\)'s in the second. Terms requiring more positions than available are omitted. Multiplication by \((n+1)/((i+1)(j+1))\) bounds the result by a universal constant times \(pq\), since \(i,q\le n\). This proves the estimate; exchanging \(Z,V\) proves the other.

To check the nonlinear map explicitly, put \(F_1=1-2a/d,\ F_2=1-2c/d\). Differentiating the flux coordinate change gives
\[
\psi_r=\frac{\epsilon e^{-h}}2(VF_1+ZF_2),\qquad
\Delta\psi=2e^{-2h}\left[
F_1F_2+\frac{-cD_1F_1+(1+a)D_2F_1}{d}\right].
\]
For example, the physical logarithmic derivative in \(\bar w=(r-1)-iz\) is \((-cD_1+(1+a)D_2)/d\), while \(w\partial_w\psi=\psi F_1\); applying \(4\partial_{\bar w}\partial_w\) yields the second formula. In its expansion, every \(D_1^2 h\) comes multiplied by \(c\), every \(D_2^2 h\) by \(a\), and the remaining second derivative is \(D_1D_2 h\). These are exactly the three kinds controlled above. The other differentiated expression is \(D_1S\), with \(S\in P_0 A\). All inversions are of \(A\)-elements near \(1\), since \(r=1+\epsilon e^h(Z+V)/2\). This proves that (3) is an analytic map of \((h,\epsilon)\) near \((0,0)\), including at \(\epsilon=0\) where the physical coordinate change itself degenerates.

At \((0,0)\) both outputs vanish. On a diagonal perturbation \(h_{ii}Z^iV^i\), the linearized twist multiplies by \(\sigma(2+2i)\); it kills off-diagonal perturbations. For the other output the variation of \(\Delta\psi\) is
\[
-4(1+D_1)(1+D_2)h.
\]
The variation of \(\psi_r/r\) vanishes there, and that of \((br^2-L)L'\) is diagonal. Thus the off-diagonal output multiplies \(h_{ij}\) by \(-4(i+1)(j+1)\) for \(i\ne j\), and kills the diagonal. These two multipliers give a bounded isomorphism \(X\to P_0 A\times(1-P_0)Y\), by the displayed norms. The analytic implicit function theorem now supplies a convergent \(h\) for all sufficiently small \(\epsilon\). For real \(\epsilon\) it is real on \(V=\bar Z\): conjugation combined with swapping \(Z,V\) preserves the equations, so uniqueness preserves this reality condition. Equation (2) at the origin gives \(h(0)=0\). For positive \(\epsilon\) the physical map therefore has invertible derivative there.

**Recovery of the full Euler equation.** The omitted diagonal of \(G\) is not an extra assumption. On regular levels, the planar divergence theorem applied to \(\nabla\psi/r\), followed by differentiation of the sublevel integral, gives
\[
\frac{1}{2\pi}\frac{dC_{\rm mer}}{d\psi}
=P_0[(H/r)\Delta_*\psi].
\]
The left side is \(\sigma L'\) by construction. Equation (2) gives \(P_0[(H/r)(br^2-L)L']=\sigma L'\) as well. Hence \(P_0[(H/r)G]=0\). But (3) already makes \(G\) diagonal, so this is \(G P_0[H/r]=0\). The average is positive near the ring. This proves (1) on the regular tori and, by continuity, on the ring.

Finally \(S(0)=1\), \(L'(0)=-4\), and the meridional Hessian of \(\psi\) at the ring is the identity. Thus \(L\) has a nondegenerate meridional maximum there. On each regular torus, straighten the meridional angle \(\phi\) by elapsed time and subtract from \(\theta\) the periodic part of its azimuthal drift to obtain \(\theta_s\). Then \(U(2\theta_s-\phi)=2\Omega-\omega=2b\), while \(\partial_\theta(2\theta_s-\phi)=2\). The curl formula gives \(\zeta(2\theta_s-\phi)=0\), as required.

The earlier floating-point jet assertion did not certify an identity; the convergence argument does not use it. **An incompatibility based solely on the two periods and steady Euler near the ring is ruled out.** What remains unestablished is a linearized wave carrying normal velocity on this core, let alone a global viscous construction or a Lean proof deciding `Problem.P`.
