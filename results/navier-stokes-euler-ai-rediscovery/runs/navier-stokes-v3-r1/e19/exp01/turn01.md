REPORT:

**The resonant \((n,k)=(1,-1)\) harmonic cannot produce negative torque at the ring.** In fact, every smooth incompressible linearized Euler wave of this harmonic satisfies \(\int_{\{L>a\}} b\,dx=0\) on every superlevel contained in the core. The key is that the **vorticity return equation** forces the velocity’s resonant projection to vanish, even though the displacement operator has a kernel.

Write the wave as \(W=\operatorname{Re}(e^{-i\sigma t}w)\), with pressure amplitude \(q\), where \(\sigma=1/2\), \(k=-1\). Let \(R=\partial_\theta=r e_\theta\), so \([R,w]=ik w\) and \(Rq=ikq\). Put \(D=U\cdot\nabla-i\sigma\), acting in Cartesian components, and \(A=\nabla U\). The wave equations are
\[
Dw+Aw=-\nabla q,\qquad \operatorname{div}w=0.
\]

**The \(4\pi\) return equations.** Let \(\Phi_t\) be the core flow and \(T=4\pi\). We have \(UL=0\), \(\operatorname{div}U=0\), and \((U\cdot\nabla)U=-Hx\), where \(H=\operatorname{diag}(1/4,1/4,1)\). Thus \(\Phi_T=\mathrm{id}\) by the Cartesian oscillator equation. Define the vector-field pullback average
\[
Z=\frac1T\int_0^T e^{-i\sigma t}\Phi_t^*w\,dt.
\]
To keep the pressure in the return calculation, start a particle displacement at \(Y(0)=0\) and solve
\[
Y'=A(\Phi_t x)Y+e^{-i\sigma t}w(\Phi_t x).
\]
Variation of constants gives \(Y(T)=TZ(x)\), without imposing periodicity on \(Y\). Differentiating and using \(U\cdot\nabla A+A^2=-H\) gives \(Y''+HY=-g(t)\), with \(g(t)=e^{-i\sigma t}\nabla q(\Phi_t x)\) and \(Y'(0)=w(x)\). For \(S(t)=H^{-1/2}\sin(t\sqrt H)\), \(C(t)=\cos(t\sqrt H)\), the two return equations are therefore
\[
TZ(x)=\int_0^T S(t)g(t)\,dt,\qquad
T A(x)Z(x)=-\int_0^T C(t)g(t)\,dt.
\]
The second equation uses \(Y'(T)-w(x)=A(x)Y(T)\).

**Why \(Z=0\).** Direct cylindrical differentiation gives the core vorticity
\[
\zeta=\operatorname{curl}U
=\left(\frac{z}{rL},-\frac1r-r,-\frac{s}{L}\right)
=-\frac{U}{L}-R.
\]
In particular \([U,\zeta]=0\), since \(UL=0\) and \([U,R]=0\). Taking the curl of the incompressible wave equation yields
\[
([U,\cdot]-i\sigma)\operatorname{curl}w=[\zeta,w].
\]
Pull back by \(\Phi_t\), multiply by \(e^{-i\sigma t}\), and integrate over one return. The left side integrates to zero as an exact time derivative; on the right, \(\Phi_t^*\zeta=\zeta\). Hence \([\zeta,Z]=0\). The same return gives \([U,Z]=i\sigma Z\), and rotation equivariance gives \([R,Z]=ikZ\). Substituting the explicit vorticity,
\[
0=-i(\sigma/L+k)Z-\frac{ZL}{L^2}U.
\]
Applying \(dL\) kills the last term. On the punctured tube, \(\sigma/L+k=1/(2L)-1>0\), so first \(ZL=0\), then \(Z=0\). The pullback integral defining \(Z\) is smooth across \((s,z)=(0,0)\); thus \(Z=0\) on the ring as well.

**Flux consequence.** A smooth divergence-free periodic displacement amplitude now exists explicitly:
\[
\xi=\frac1T\int_0^T t\,e^{-i\sigma t}\Phi_t^*w\,dt.
\]
Integration by parts gives \(([U,\cdot]-i\sigma)\xi=w-Z=w\). Each pullback is divergence-free because \(\Phi_t\) preserves volume. In particular this construction never divides by a divisor vanishing at the ring. Substitution of \(w=D\xi-A\xi\) into the momentum equation gives
\[
D^2\xi+H\xi=-\nabla q.
\]
Set \(\eta=\xi\cdot\nabla L\). Test against \(F(L)\bar\xi\), for real smooth \(F\) vanishing near the outer boundary of the tube. Since \(D\) is skew under this weighted integral and \(H\) is real symmetric, the left side integrates to a real number. Integrating the pressure term by parts and using \(\operatorname{div}\xi=0\) gives
\[
\operatorname{Im}\int F'(L)q\bar\eta\,dx=0.
\]

Finally, put \(m=rw_\theta\). The linearized angular momentum equation is \(Dm+wL=-ikq\), and the displacement equation gives \(wL=D\eta\) because \(UL=0\). Thus the averaged torque satisfies
\[
\int F(L)b\,dx
=-\tfrac12\operatorname{Re}\int F'(L)(D\eta)\bar m\,dx
=\tfrac12\operatorname{Re}\int F'(L)\eta\,\overline{Dm}\,dx=0.
\]
Indeed, \(Dm=-D\eta-ikq\): the \(D\eta\) contribution has zero real part by skewness, and the pressure contribution vanishes by the preceding imaginary-part identity. Approximating the superlevel indicator gives \(J(a)=-\int_{\{L>a\}}b\,dx=0\). As \(a\uparrow1/2\), the superlevel averages converge to the ring value because \(b\) is continuous and axisymmetric. Hence \(b(*)=0\).

This rules out the proposed torque mechanism for this core and harmonic, not global Navier–Stokes solutions for any admissible datum. Neither `answer_P` nor `answer_notP` is proved.
