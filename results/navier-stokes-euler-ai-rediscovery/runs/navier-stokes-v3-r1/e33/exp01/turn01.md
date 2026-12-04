REPORT:

The matched lift leaves a nonzero **dipole component** of \(n\cdot\operatorname{curl}(\partial_t^2G)\). Its pairing with a fixed annular test grows linearly in \(\lambda\), although the initial kinetic energies stay bounded. Higher potential multipoles in the acceleration cannot cancel this pairing. This obstructs uniform jet control for the lift; it proves neither `answer_P` nor `answer_notP`.

**The packet and its harmonic jet.** Write \(r=|x|\), \(n=x/r\), \(e=(0,0,1)\), and \(\mu=e\cdot n\). Fix the cutoff \(\chi=1-\beta\) and choose a smooth radial \(\eta\) supported in \(R<r<2R\) with \(\chi'\eta\not\equiv0\). Set
\[
 b(x)=\eta(r)(e\times x),\qquad
 U=e\times\nabla\psi,\qquad
 u_0^\lambda(x)=\lambda U(\lambda x)+b(x),
\]
where \(\psi\) is a nonconstant smooth radial bump supported in the unit ball. Both fields are divergence-free, and \(b\cdot n=0\). For large \(\lambda\) their supports are disjoint, so
\[
 \|u_0^\lambda\|_2^2=\|b\|_2^2+\lambda^{-1}\|U\|_2^2.
\]
Use the smooth local unforced solution at fixed \(\nu>0\). All dots below denote derivatives at \(t=0\); annular \(O(1)\) errors are bounded in each fixed spatial \(C^k\) norm.

Let \(\Phi=(4\pi r)^{-1}\), \(C(z,w)=(z\cdot\nabla)w\), and let \(W_Z=\nu\Delta Z-C(Z,Z)-\nabla p_Z\), with \(p_Z=\partial_{ij}\Phi*(Z_iZ_j)\). Disjoint support and scaling give the exact identity
\[
 \dot u(x)=\lambda^3 W_U(\lambda x)+W_b(x).
\]
On the annulus the packet contribution is \(O(\lambda^{-1})\), also after any fixed number of spatial derivatives: outside the packet it is a pressure gradient with kernel \(D^3\Phi\) acting on a stress of \(L^1\) norm \(O(\lambda^{-1})\).

Put \(D=\|\nabla U\|_2^2>0\) and \(M=\int(U\otimes W_U+W_U\otimes U)\). Rotation symmetry about \(e\) makes \(M\) scalar on \(e^\perp\) with no mixed axial entries. Its axial entry is zero since \(U\cdot e=0\). Integration by parts gives \(\operatorname{tr}M=2\int U\cdot W_U=-2\nu D\): the pressure and transport terms integrate to zero by incompressibility. Thus \(M=-\nu D(I-ee^\top)\).

In \(\partial_t(u\otimes u)\), the packet self-term has integral \(\lambda M\), support of radius \(\lambda^{-1}\), and absolute first spatial moment \(O(1)\). Replacing its pressure kernel on the annulus by the kernel at the packet center therefore costs \(O(1)\). The core cross-term involving \(W_b\) has \(L^1\) norm \(O(\lambda^{-2})\); the terms supported on \(\operatorname{supp} b\) are uniformly smooth with fixed compact support, so their pressure derivatives are bounded by moving derivatives onto the source in the Newtonian convolution. Consequently, on the annulus,
\[
 \dot p=\lambda M:D^2\Phi+O(1)
       =\lambda\,\frac{\nu D}{4\pi r^3}(3\mu^2-1)+O(1).
\]
The other terms of the once-differentiated velocity equation are bounded there. Hence
\[
 \ddot u=\lambda h+O(1),\qquad
 h=-\nabla\!\left[\frac{\nu D}{4\pi r^3}(3\mu^2-1)\right],
 \qquad h\cdot n=\frac{3\nu D}{4\pi r^4}(3\mu^2-1).
\]

**Matching and differentiating the residual.** Use \(A(0)=0\) and the stated matching ODE \(\dot A=-(3/(4\pi))[\int V\otimes V]_0\). Initially \(V=\chi b\) on the annulus and \(V=u\) in the core. Thus \(\dot A=O(1)\), and \(\dot V=T_\chi\dot u+L_{\dot A}=O(1)\) on the annulus. Differentiating the ODE gives
\[
 \ddot A=-\frac{3}{4\pi}\lambda[M]_0+O(1):
\]
the core contributes \(\lambda M+O(1)\) since \(\dot V=\dot u\) there, and the annular contribution is bounded. For \(B=-3[M]_0/(4\pi)\), one has \(\nabla H_B=h\). Therefore
\[
 \ddot V=T_\chi\ddot u+T_\beta\nabla H_{\ddot A}
        =\lambda(T_\chi h+T_\beta h)+O(1)=\lambda h+O(1).
\]
The spherical correction preserves the stated smooth error bounds by elliptic regularity on the fixed unit sphere.

Write \(\mathcal R z=n\cdot\operatorname{curl}z\). Exactly, \(\mathcal R(T_s z)=s\mathcal Rz\): the correction is a spherical gradient on each sphere, and \(n\cdot(\nabla s\times z)=0\). In particular \(\mathcal R\dddot V=\chi\mathcal R\dddot u\), with no estimate on \(\dddot A\) needed. Substitute the twice-differentiated original equation for \(\dddot u\). Both diffusion terms, \(\chi\mathcal R\Delta\ddot u\) and \(\mathcal R\Delta\ddot V\), are \(O(1)\) since \(\Delta h=0\). The terms quadratic in first time derivatives are \(O(1)\), and both pressure gradients disappear. The two remaining convection terms give
\[
\begin{aligned}
 \lambda^{-1}\mathcal R\ddot G
 &=\mathcal R\big(C(h,\chi b)+C(\chi b,h)\big)
   -\chi\mathcal R\big(C(h,b)+C(b,h)\big)+O(\lambda^{-1})\\
 &=\chi'\mathcal R\big((h\cdot n)b\big)+O(\lambda^{-1})\\
 &=\frac{3\nu D}{4\pi}\chi'\eta\,r^{-4}(12\mu^3-8\mu)+O(\lambda^{-1}).
\end{aligned}
\]
The last equality uses \(\mathcal R(F(r,\mu)(e\times x))=2\mu F-(1-\mu^2)\partial_\mu F\).

In particular, take the fixed test \(\varphi(x)=\chi'(r)\eta(r)r^{-4}\mu\). Since \(\int_{S^2}\mu(12\mu^3-8\mu)\,d\omega=-16\pi/15\), the exact normalized limit is
\[
 \boxed{\displaystyle
 \lim_{\lambda\to\infty}\lambda^{-1}\int\varphi\,\mathcal R\ddot G\,dx
 =-\frac{4\nu D}{5}\int_R^{2R}(\chi'\eta)^2r^{-6}\,dr<0.}
\]

**Why higher multipoles miss this test.** Even an additional higher-mode solenoidal lift \(g\) in \(\ddot V\) cannot change its convection pairing with \(V(0)=a(r)k\), where \(a=\chi\eta\) and \(k=e\times x\). Indeed, spherical integration by parts gives \(\int_{S^2}\mu\mathcal R F\,d\omega=r^{-2}\int_{S^2}k\cdot F\,d\omega\). For \(F=C(g,ak)+C(ak,g)=\operatorname{div}S\), the tensor \(S=g\otimes ak+ak\otimes g\) is symmetric. Since \(\nabla k\) is antisymmetric, \(k\cdot F=\operatorname{div}(Sk)\). Taking the spherical average of this divergence yields
\[
 \int_{S^2}\mu\mathcal R F\,d\omega
 =r^{-4}\partial_r\!\left[r^4a(r)\int_{S^2}(1-\mu^2)(g\cdot n)\,d\omega\right].
\]
For a lifted multipole of degree \(\ell\ge3\), \(g\cdot n\) still has degree \(\ell\), whereas \(1-\mu^2\) has only degrees zero and two. The pairing is exactly zero at every radius. Its diffusion contribution also vanishes: \(\mathcal Rg=0\) for a lifted potential, and \(\Delta(x\cdot\operatorname{curl}g)=x\cdot\operatorname{curl}\Delta g\). A potential jet entering directly in \(\dddot V\) is already annihilated by \(\mathcal R\).

This rules out repairing the tested jet by adding higher potential accelerations while retaining the same initial lift and bounded first velocity jet. The data vary with \(\lambda\), and the calculation concerns only \(t=0\); it gives no singularity or failure of smooth extension for any one solution.
