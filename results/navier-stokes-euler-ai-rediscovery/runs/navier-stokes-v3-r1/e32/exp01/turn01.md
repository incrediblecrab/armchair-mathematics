REPORT:
The five quadrupole equations can be solved with bounded coefficients and bounded first derivatives up to any prescribed finite breakdown time, by taking the gluing radius large enough. A matched lift really does cancel the quadrupole part of the core pressure in the annular curl. But that curl has an independent cubic-harmonic test. On genuine local Navier–Stokes solutions, its first time derivative can be arbitrarily large even when all five quadrupole coefficients vanish identically and the initial energy tends to zero. This does not exhibit a nonsmooth time jet at breakdown for a single solution. Neither Lean theorem is proved.

**Lifts.** Write \(r=|x|\), \(n=x/r\), and take \(\beta(r)=\beta_0(r/R)\), zero for \(r\le R\) and one for \(r\ge 2R\). Put \(\chi=1-\beta\). For a solenoidal field \(z\) with zero flux through each sphere, define
\[
T_s z=sz-rs'\nabla_S\Delta_S^{-1}(z\cdot n),
\]
using the mean-zero inverse on the unit sphere. The tangential correction has divergence \(-s'(z\cdot n)\), so \(T_s z\) is solenoidal, and \(T_\chi+T_\beta=I\). Take \(w=T_\chi u\) for the original solution \(u\). Since \(\|\nabla_S\Delta_S^{-1}\|_{L^2_0\to L^2}\le 1/\sqrt2\) and \(r\chi'\) is bounded independently of \(R\), \(\|w\|_2\le C\|u\|_2\).

Let \(A\) range over symmetric trace-free \(3\times3\) matrices. Set \(Y_A(n)=n^TAn\), \(Q_A=r^2Y_A\), \(H_A=r^{-3}Y_A\). The five lifts are \(L_A=T_\beta\nabla H_A\) on any basis of this matrix space. Since \(\Delta_SY_A=-6Y_A\),
\[
L_A=r^{-4}\left[-3\beta Y_A n+
       \left(\beta-\tfrac12r\beta'\right)\nabla_SY_A\right].
\]
This is zero in the core and equals \(\nabla H_A\) outside \(2R\). Take \(V=w+L_{A(t)}\). Choose pressure \(\pi=p\) in the core and \(\pi=-H_{A'}-\tfrac12|\nabla H_A|^2\) outside \(2R\), interpolating in the annulus. Then
\[
G=V_t+(V\cdot\nabla)V-\nu\Delta V+\nabla\pi-\chi f
\]
is annular for \(t<T\). The issue is its extension through \(T\).

**The coupled ODE.** For trace-free symmetric \(B\), take the compact solenoidal test
\(\Phi_B=\operatorname{curl}[\zeta(\nabla Q_B\times x)/3]\), with radial \(\zeta=1\) on a neighborhood of \(r\le2R\). There \(\Phi_B=\nabla Q_B\). Integration inside and outside a matching sphere gives
\[
\int L_A\cdot\Phi_B
=\int_{S_r}(Q_B\partial_r H_A-H_A\partial_r Q_B)
=-5\int_{S^2}Y_AY_B=-\frac{8\pi}{3}\operatorname{tr}(AB).
\]
Both \(w_t\) and \(\Delta V\) are compactly supported solenoidal fields and pair to zero. In the convection pairing one may replace \(\Phi_B\) by \(\nabla Q_B\): outside the matching sphere convection is \(\nabla(|\nabla H_A|^2/2)\), the two tests are divergence-free with identical boundary values, and the flux at infinity vanishes. Thus convection pairs to \(-2\int(V\otimes V):B\).

Write \([D]_0\) for the symmetric trace-free part and \(I_R=\int_0^\infty r^{-4}(\beta')^2\,dr\). Setting the five pairings of \(G\) to zero gives
\[
\boxed{\displaystyle
 A'=-\frac{3}{4\pi}
 \left[\int\big(w\otimes w+w\otimes L_A+L_A\otimes w+(\chi f)\otimes x\big)\,dx\right]_0
 -\frac37 I_R[A^2]_0 .}
\]
In particular the lifts' self-convection does **not** vanish. To compute it, write \(L_A=r^{-4}(dAn+eY_An)\), where \(d=2\beta-r\beta'\), \(e=-5\beta+r\beta'\). The spherical averages of products of two, four and six coordinates give
\[
\int (L_A\otimes L_A):B
=4\pi\operatorname{tr}(A^2B)\int_0^\infty r^{-6}
 \left(\frac{d^2}{3}+\frac{4de}{15}+\frac{8e^2}{105}\right)dr.
\]
With \(h=r\beta'\), the bracket is \((60\beta^2-24\beta h+15h^2)/105\). Integration by parts gives \(\int r^{-6}\beta h=(5/2)\int r^{-6}\beta^2\), leaving exactly \((4\pi/7) I_R\operatorname{tr}(A^2B)\).

For \(A(0)=0\), finite \(T\), and \(\sup_{t<T}\|u(t)\|_2<\infty\), the ODE itself is no obstacle. Indeed \(\|L_A\|_2\le C R^{-5/2}|A|\), \(I_R=R^{-5}I_1\), and admissibility bounds \(\int |x||f(x,t)|\,dx\) uniformly. Hence
\[
|A'|\le D+bR^{-5/2}|A|+cR^{-5}|A|^2
\]
with \(D\ge1,b,c\) independent of \(R\). Choose \(R\) so the last two terms sum to at most \(D\) on \(|A|\le2D(T+1)\). Integration gives \(|A(t)|\le2Dt\) before any first exit, ruling out that exit and giving ODE continuation on \([0,T)\). This yields a Lipschitz limit at \(T\), not smooth time jets.

**The curl test.** Direct differentiation gives
\[
\operatorname{curl} L_A=d_2(r)n\times\nabla_SY_A,\qquad
d_2(r)=r^{-4}(2\beta'-r\beta''/2).
\]
This radial factor is not identically zero: otherwise \(\beta'=Cr^4\), incompatible with the cutoff. With \(\Omega=\operatorname{curl}V\), the exact residual curl is
\[
\operatorname{curl}G
=\partial_t\operatorname{curl}w+d_2 n\times\nabla_SY_{A'}
 +(V\cdot\nabla)\Omega-(\Omega\cdot\nabla)V-\nu\Delta\Omega
 -\operatorname{curl}(\chi f).
\]
It would be incorrect to infer an obstruction from the \(A'\) term alone. For instance, take unforced data supported strictly inside \(R\). Initially \(u_t=-\nabla p\) on the annulus. A pressure mode \(r^{-\ell-1}Y\) there contributes to \(\partial_t\operatorname{curl}w\) precisely
\[
\operatorname{curl}T_\beta\nabla(r^{-\ell-1}Y)
=r^{-\ell-2}(2\beta'-r\beta''/\ell)n\times\nabla_SY,
\]
because \(T_\chi=I-T_\beta\). For a unit-normalized \(Y\), its coefficient in the decaying pressure is \((2\ell+1)^{-1}\int(u\otimes u):D^2(r^\ell Y)\), by Green's identity applied to \(-\Delta p=\partial_i\partial_j(u_i u_j)\). At \(A(0)=0\) the ODE therefore cancels the degree-two pressure contribution exactly. It does nothing to a degree-three contribution.

There is a pressure-independent way to track that surviving mode at later times. Take \(Q=x_1x_2x_3\) and \(K=\zeta(\nabla Q\times x)/4\), so \(\operatorname{curl}K=\nabla Q\) throughout the gluing region. The same integration by parts gives
\[
\int\operatorname{curl}G\cdot K
=-\int (V\otimes V):D^2Q-\int\chi f\cdot\nabla Q.
\]
Here the boundary pairing with \(L_{A'}\) vanishes by degree-two/degree-three spherical orthogonality. The convection flux at infinity still vanishes since \(V=O(r^{-4})\). Thus smooth extension of the annular force requires smooth extension of this scalar, regardless of pressure.

**Independence on actual solution segments.** Let \(a=(1,1,1)\), \(e=a/\sqrt3\), and \(U=e\times\nabla\psi\ne0\) for a smooth radial bump supported in the unit ball. Place \(\lambda U(\lambda(x-a))\) at \(a\), and its three rotated copies at the other even-sign-flip images of \(a\). These four packets are disjoint for \(\lambda\ge1\). Their sum \(u_\lambda\) is solenoidal and equivariant under even coordinate sign flips and cyclic permutations. The unforced local strong solution preserves these symmetries by uniqueness, as does \(w\) by the radial construction. Consequently \(\int w\otimes w\) is scalar: sign flips kill off-diagonals and cyclic permutations equalize diagonals. The five-equation ODE with zero initial coefficient has \(A\equiv0\).

Fix \(R>4\) for the whole family. Put \(M(t)=\int(w\otimes w):D^2Q\). At \(a\), \(D^2Q(a)=3ee^T-I\), which acts as \(-I\) on the packet velocity; the rotated identity holds at each other center. The Hessian is linear, so its deviation from the center value on each packet is \(O(\lambda^{-1})\). Since \(w=u\) in the core and initially vanishes off the packets,
\[
M'(0)=-2\int u_t(0)\cdot u_\lambda
       +O\!\left(\lambda^{-1}\|u_\lambda\|_2\|u_t(0)\|_2\right).
\]
The projected equation gives \(\|u_t(0)\|_2\le\nu\|\Delta u_\lambda\|_2+\|(u_\lambda\cdot\nabla)u_\lambda\|_2=O(\lambda^{3/2})\), while \(\|u_\lambda\|_2=2\lambda^{-1/2}\|U\|_2\). The error is therefore \(O(1)\). The initial energy identity gives the leading term exactly:
\[
M'(0)=8\nu\lambda\|\nabla U\|_2^2+O(1).
\]
In particular the fixed annular curl pairing has unbounded first time derivative across this family, with identically zero quadrupole coefficients and vanishing initial energy.

The quadrupole repair thus works for its intended five moments, but those moments and the energy bound do not control even the first time jet of the remaining curl. The example varies the datum and evaluates at a regular time. It neither proves failure of smooth extension for one breaking solution nor supplies the missing extension estimate.
