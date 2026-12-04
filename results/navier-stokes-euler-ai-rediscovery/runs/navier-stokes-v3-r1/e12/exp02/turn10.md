REPORT:

Neither `answer_P` nor `answer_notP` is proved. The main result of this line is a **conditional continuation estimate that charges only positively oriented helicity transfer**. There is also a static obstruction: smooth, divergence-free Schwartz data can exceed the viscous threshold, and rescalings of one such field have a nonsummable transfer cost at a summable enstrophy cost. What is missing is a bound on how long an actual solution can sustain those configurations.

**Positive transfer in physical space.** Use viscosity one and the notation \(A,D,S,a,b\) of the question. Put \(H=(a,b)\), \(h=|H|\), and \(g=[u\cdot(a\times b)]_+/(|u|h)\), zero at a zero denominator. Orthogonality of the Fourier helicity projections gives \(\|\Lambda^{1/2}H\|_2^2=D\). Thus Hölder and \(\dot H^{1/2}\hookrightarrow L^3\) give
\[
 [S]_+\le 2\int |u|hg\le C\sqrt{AD}\,\|g\|_3.
\]
On a slab of length \(n^{-2}\), restricting \(g\) to a region of volume at most \(\phi n^{-3}\) and amplitude at most \(dn^2\) costs at most \(n^{-2}(dn^2)^2(\phi n^{-3})^{2/3}=d^2\phi^{2/3}\) in squared exposure. No summable estimate for the actual solution's regions and their complements was obtained.

Two sharper spatial tests were established analytically. With \(V=4\pi/3\), set
\[
 M=\sup_{\lambda>0}\lambda|\{g>\lambda\}|^{1/3},\qquad
 K=\sup_x\int\frac{g(y)}{2\pi^2|x-y|^2}\,dy,\qquad
 B=\min\!\left(K,\frac{\pi M}{2V^{1/3}}\right).
\]
Then \(\int g|v|^2\le B\|\Lambda^{1/2}v\|_2^2\). For the \(K\) bound, apply the Schur test to \(\sqrt g\,\Lambda^{-1}\sqrt g\) on \(\{g>0\}\) with weight \(\sqrt g\). For the \(M\) bound, symmetric decreasing rearrangement bounds the rearranged weight by \(M/(V^{1/3}|x|)\), and does not increase the fractional Dirichlet form of the rearranged \(|v|\). The fractional Hardy constant is \(\pi/2\): the Schur weight \(|x|^{-3/2}\) for \(|x|^{-1/2}\Lambda^{-1}|x|^{-1/2}\) gives this constant using \(\int |x-y|^{-2}|y|^{-2}dy=\pi^3/|x|\). Applying weighted Cauchy–Schwarz to \(u,H\) now gives \(S\le 2B\sqrt{AD}\). Keeping the viscous subtraction, for \(AD>0\),
\[
 W_\varepsilon\le
 \big[2B-(1-\varepsilon)\sqrt{D/A}\big]_+^2.
\]

The distinction between the tests is measurable. For \(g=an\min(n,1/|x|)\) on the unit ball and zero outside, radial integration gives \(M^3=V(an)^3\) and \(\|g\|_3^3=M^3(1+3\log n)\). With \(n=2^j\), \(a=j^{-5/6}\), the weak squared slab costs are summable and the strong ones dominate a harmonic series. For \(g=n^2\mathbf1_E\) on an ellipsoid with semiaxes \(L=L_1=L_2=n^{-1/2}\), \(w=n^{-3/2}\), the weak squared slab cost is \(V^{2/3}n^{1/3}\), while
\[
 n^{-2}K^2=\frac{4n\,\operatorname{arcosh}(n)^2}{\pi^2(n^2-1)}
\]
is dyadically summable. Indeed, centering the kernel separately on the transverse disks and the axial intervals maximizes the potential at the origin. Radial integration there gives \(K/n^2=(2L/\pi)\int_0^1(1+((L/w)^2-1)z^2)^{-1/2}dz\). These are scalar geometry tests, not solution trajectories.

**Keeping the sign through spatial averaging.** At the boundary, put \(\sigma=u\cdot(a\times b)/h\), zero where \(h=0\). Since \(\big||H(x)|-|H(y)|\big|\le |H(x)-H(y)|\), the difference-quotient formula gives \(\|\Lambda^{1/2}h\|_2\le\sqrt D\). Consequently \(S=2\int \sigma h\le 2\|\sigma\|_{\dot H^{-1/2}}\sqrt D\). Cancellation before taking the norm matters: for the scalar model \(\sigma=n^3 e^{-n^2|x|^2/2}\sin(mnx_1)\), the two shifted Fourier Gaussians give
\[
 n^{-2}\|\sigma\|_{\dot H^{-1/2}}^2
 =\frac{\pi^{3/2}\operatorname{erf}(m)}{2m}-\pi e^{-m^2}.
\]
In contrast, pairing \(\sigma_+\) with \(e^{-n^2|x|^2/2}\), using reflection and \(|\sin|\ge\sin^2\), gives \(n^{-2}\|\sigma_+\|_{\dot H^{-1/2}}^2\ge\pi^2(1-e^{-m^2})^2/32\). Thus \(m=j^2\) gives summable signed costs but not positive-part costs. This model does not assert realizability of \(\sigma\).

For the actual helicity fields there is an exact signed identity. Write \(U_s=e^{-s\Lambda}u\), lift \(a_s,b_s,H_s\) by the same semigroup, and put \(E_s=(\nabla U_s+\nabla U_s^\top)/2\). For a smooth Schwartz solenoidal snapshot,
\[
 S=-4\int_0^\infty\!\!\int a_s\cdot E_s b_s\,dx\,ds.
\]
Indeed, \(\partial_sU_s=-(a_s+b_s)\) contributes zero when dotted with \(a_s\times b_s\). The helicity signs give \(\partial_s a_s=-\operatorname{curl}a_s\), \(\partial_s b_s=\operatorname{curl}b_s\), hence
\[
 \partial_s(a_s\times b_s)
 =-\operatorname{div}\!\left(a_s\otimes b_s+b_s\otimes a_s-(a_s\cdot b_s)I\right).
\]
Integrating by parts against \(U_s\) removes the trace term and gives \(\partial_s(2\int U_s\cdot(a_s\times b_s))=4\int a_s\cdot E_sb_s\). The upper endpoint vanishes by \(L^2\) decay of the lifted derivatives and boundedness of \(U_s\). In particular this removes uniform sweeping: for the periodic check \(u=(c,\cos x_1,0)\), \(c>0\), the boundary positive transfer density has mean \(c/(2\pi)\), but the lifted strain transfer is identically zero at every height.

**A conditional viscous threshold, and a limitation of the height test.** Set \(F=[-a_s\cdot E_sb_s]_+/|H_s|^2\), zero at a zero denominator. At a fixed physical time choose a cap \(q\ge0\), and let \(d\mu=(F-q)_+\,dx\,ds\). If \(\mu(0<s<R)\le mR^2\) for every \(R>0\), then
\[
 \boxed{\quad S\le \frac{4m}{\pi^2}D+2qA.\quad}
\]
To see this, the trace map \(T v=e^{-s\Lambda}\Lambda^{-1/2}v\) has \(TT^*\) kernel
\[
 \frac{1}{2\pi^2(|x-y|^2+(s+t)^2)}.
\]
This follows by integrating \(e^{-(s+t)k}\sin(k|x-y|)\) in the radial Fourier inversion. For the Schur weight \(1/t\), discard \(|x-y|^2\) in the denominator and set \(w(t)=1/(t(s+t)^2)\). The resulting kernel integral is bounded by
\[
 \frac{m}{2\pi^2}\int_0^\infty -w'(t)t^2\,dt
 =\frac{m}{\pi^2}\int_0^\infty(s+t)^{-2}dt
 =\frac{m}{\pi^2s}.
\]
Thus \(\int |H_s|^2d\mu\le(m/\pi^2)D\). The cap contributes \(4q\int_0^\infty\|H_s\|_2^2ds=2qA\) by Plancherel. The trace constant is sharp under this mass hypothesis alone: on one vertical line take \(d\mu=2mt\,dt\) and test with \(t^{-1}\mathbf1_{[1,L]}\). The Rayleigh quotient is \((m/\pi^2)\log((L+1)^2/(4L))/\log L\), tending to \(m/\pi^2\).

There is an important small-height obstruction: if \(F(0,x)>q\) on an open patch where \(H_0\ne0\), continuity on a smaller patch gives \(\mu(0<s<R)\ge cR\) for all small \(R\). **The global height test therefore cannot discount a smooth positive boundary patch above the cap**, however small its volume.

A localized version avoids that defect. It suffices to assume
\[
 \mu\big(B(x,R)\times(0,h)\big)\le mRh
 \qquad(0<h\le R,\ x\in\mathbb R^3).
\]
The resulting bound is \(S\le(16m/\pi^2)D+2qA\). Indeed, layer cake in \(t\) bounds the integral of \(t^{-1/2}\) on \(B(x,R)\times(0,R)\) by
\[
 R^{-1/2}mR^2+\tfrac12\int_0^R h^{-3/2}mRh\,dh=2mR^{3/2}.
\]
Majorize the trace kernel by \((2\pi^2)^{-1}\max(|x-y|,s,t)^{-2}\). Layer cake in \(R\) then bounds its action on \(t^{-1/2}\) by \((2\pi^2)^{-1}\int_s^\infty 2R^{-3}(2mR^{3/2})\,dR=(4m/\pi^2)s^{-1/2}\), as needed for Schur.

Either estimate gives a continuation criterion if the coefficient of \(D\) stays below \(1-\delta\) for some \(\delta>0\) and \(\int_0^T q(t)\,dt<\infty\). In the supplied smooth-solution energy identity, absorption leaves \(A'/2+\delta D\le 2qA+\sqrt A\|\Lambda^{1/2}f\|_2\). Gronwall bounds \(A\), integration bounds \(\int D\), and \(\|u\|_6^4\le CAD\) gives continuation. Neither mass smallness nor integrability of the required cap was established for general solutions.

**Why the remaining step is dynamical.** Take the periodic seed \(U=(0,\cos x,\cos y+\sin(x+y))\) and \(r=\sqrt2\). Its boundary transfer density is exactly
\[
 2U\cdot(a\times b)=(r-1)\cos x\,\sin(x+y)\big(\sin y-\cos(x+y)\big).
\]
It is positive on \(3/4\) of a cell, has positive-part mean \((r-1)(3/16+\pi^{-2})\), and signed mean \((r-1)/4\). These follow by setting \(z=\pi/4+x/2,\ s=x+y\): reflection reduces to \(0<z<\pi/2\), where the positive \(s\)-intervals are \((z,\pi)\) and \((\pi+z,2\pi)\). The cell quadratic densities for \(A,D\) are \(1+r/2,1+r\), from the three Fourier radii \(1,1,r\).

To obtain actual admissible snapshots on \(\mathbb R^3\), take \(V_0=(\cos(x+y)-\sin y,0,-\sin x)\) and \(u_R=64\,\operatorname{curl}(e^{-|X|^2/(2R^2)}V_0)\). These are solenoidal Schwartz fields. For each carrier \(k\ne0\), Plancherel and Gaussian domination allow replacement of \(|k+\zeta/R|^\alpha\) by \(|k|^\alpha\) with \(o(R^{3/2})\) error in \(L^2\), for \(\alpha=1/2,1,3/2\). Derivatives hitting the envelope have an extra \(R^{-1}\); nonconstant cell modes average to zero after division by \(R^3\). The cubic and quadratic envelope integrals therefore give
\[
 \lim_{R\to\infty}\frac{S_R}{D_R}
 =64\,\frac{r-1}{4(1+r)}(2/3)^{3/2}>\frac43.
\]
Fix such a large \(R\) and rescale \(u_n(X)=n u_R(nX)\). Then \(A_n=A_R,\ D_n=n^2D_R,\ S_n=n^2S_R\). Even a bound with viscous coefficient **one**, \(S_n\le D_n+2qA_n\), requires \(q/n^2>D_R/(6A_R)\). Sustaining that profile for time \(n^{-2}\) would cost a fixed amount in cap integral on every dyadic slab, whereas its enstrophy integral would cost only \(n^{-1}\|\nabla u_R\|_2^2\). The latter is dyadically summable. This rules out a static summability argument from those budgets; it does **not** construct a trajectory sustaining the profiles.

The Lean run produced no clean proof artifact: the supplied prefix failed at `eLpNorm_mono_ae hmajor`, where this build expected a measurability argument first. The scalar threshold calculation received no separate error, but it does not decide either target. The overlap test remains useful for excluding specified concentration geometries; without dynamical control of their duration or orientation, it does not settle \(P\).
