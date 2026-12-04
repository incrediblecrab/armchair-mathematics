REPORT:
I obtained the conditional reduction: **an interior velocity blowup surrounded by a regular annulus, as specified in the line of attack, implies \(\neg P\)**. The divergence correction can be written explicitly using only velocity on the annulus. Agreement with a hypothetical global witness follows from a localized difference-energy estimate; it does not require assuming that the witness satisfies a global energy inequality. This is an analytic argument, not a compiled Lean proof.

**Annular correction.** Translate the ball center to zero. Choose \(0<a<b\) so that the closed shell \(a\le |x|\le b\) lies inside the regular annulus and the blowup occurs in a compact subset of \(\{|x|<a\}\). Write \(p\) in the gauge that extends on the annulus. Choose a smooth radial cutoff \(\chi\) equal to one for \(r\le a\) and zero for \(r\ge b\). For \(t<T\), put \(g(r,n,t)=u(rn,t)\cdot n\), \(n\in S^2\). At **each** radius in the shell, the divergence theorem gives
\[
r^2\int_{S^2}g(r,n,t)\,d\sigma(n)=\int_{B_r}\operatorname{div}u\,dx=0.
\]
Multiplying by \(\chi'(r)\) and integrating in \(r\) proves the requested zero integral of \(\nabla\chi\cdot u\).

Define
\[
\Phi(r,n,t)=\frac1{4\pi}\int_{S^2}\log(1-n\cdot m)\,g(r,m,t)\,d\sigma(m),
\qquad
b_{\rm corr}(rn,t)=-r\chi'(r)\nabla_{S^2}\Phi(r,n,t).
\]
The spherical Laplacian of the kernel, including the factor \(1/(4\pi)\), is \(\delta_m-1/(4\pi)\): off \(m\) this follows by differentiation, and at geodesic distance \(\rho\) from \(m\) its singular part is \((2\pi)^{-1}\log\rho\), with unit limiting flux. Thus \(\Delta_{S^2}\Phi=g\) before \(T\). The formula is jointly smooth even through \(T\) when evaluated on the annular extension of \(u\). Indeed, locally choose a smooth rotation \(A(n)\) taking a fixed pole \(e\) to \(n\), and substitute \(m=A(n)m'\). All derivatives then fall on \(g(r,A(n)m',t)\), against the fixed integrable kernel \(\log(1-e\cdot m')\).

Extend \(b_{\rm corr}\) by zero off the shell. It is tangential, so its Euclidean divergence is \(r^{-1}\operatorname{div}_{S^2}b_{\rm corr}=-\chi'g\). Consequently
\[
U=\chi u+b_{\rm corr},\qquad Q=\chi p
\]
give a smooth, compactly supported velocity and pressure before \(T\), with \(\operatorname{div}U=0\) and \(U=u\) on the blowup region.

**Extension of the force, not of the interior velocity.** Set
\[
F=\partial_t U+(U\cdot\nabla)U-\nu\Delta U+\nabla Q.
\]
Before \(T\), \(F=0\) inside \(B_a\) by the unforced equation, and \(F=0\) outside \(B_b\) by construction. Near \(T\), evaluate the same residual formula on the annular extensions and multiply it by a second spatial cutoff supported in the regular annulus and identically one near the closed shell. Extended by zero in space, this agrees with \(F\) on the entire pre-\(T\) overlap. The second cutoff matters: the extended fields need not solve the unforced equation on the inner collar *after* \(T\). Glue on this overlap and multiply by a smooth time cutoff equal to one through \(T\) and zero before the annular extension runs out.

Now \(u_0=U(\cdot,0)\) is admissible and the extended \(F\) is admissible. If necessary, start at a regular positive time and translate it to zero. For each derivative order and real \(K\), the derivative norm times the required positive weight is bounded on the fixed compact support and zero outside it. This applies to the full space-time derivatives of \(F\).

**Exclusion of every global witness.** Fix \(0<s<T\). Suppose \(v,p_v\) is a witness for these data. Set \(w=v-U\), \(q=p_v-Q\), and
\[
D=w\otimes w+w\otimes U+U\otimes w.
\]
On \([0,s]\), \(M=\sup_t\|w(t)\|_2<\infty\) by the witness energy bound and compact smoothness of \(U\). Also \(L=\sup_t(\|U(t)\|_\infty+\|\nabla U(t)\|_\infty)<\infty\). The difference equation is
\[
\partial_t w-\nu\Delta w+\operatorname{div}D+\nabla q=0,\qquad
\operatorname{div}w=0,\qquad w(0)=0.
\]

One may use \(\pi=\sum_{ij}R_iR_jD_{ij}\) in place of \(q\) in local energy tests, without a growth assumption on \(q\). Indeed, \(\Delta(q-\pi)=0\). Against any compactly supported smooth time test in \((0,s)\), \(\nabla q\) belongs spatially to \(H^{-3}\) by the difference equation: integrate the time derivative by parts and use \(w\in L^\infty_tL^2_x\), \(D\in L^\infty_tL^1_x\), and \(L^1(\mathbb R^3)\subset H^{-2}\). The tested \(\nabla\pi\) also belongs to \(H^{-3}\) by the bounded Fourier multiplier for \(R_iR_j\). The tested difference is harmonic in \(H^{-3}\), hence zero: its Fourier transform is a weighted \(L^2\) function supported at the origin. This proves equality of the pressure gradients in distributions.

Take \(\theta=\theta_0(x/R)\), where \(0\le\theta_0\le1\) is smooth, compactly supported and one on the unit ball. Take \(R\ge1\) large enough to contain the support of \(U\) in \(B_R\). Write
\[
H_R=\tfrac12\int\theta^4|w|^2,\qquad G=\|\nabla(\theta^2w)\|_2 .
\]
The key pressure-flux estimate uses the cancellation \(a^3-3ab^2+2b^3=(a-b)^2(a+2b)\). For \(S=R_iR_j\) and \(h=w_iw_j\), it gives
\[
\theta^3 Sh=3\theta S(\theta^2h)-2S(\theta^3h)+\mathcal E_R h,\qquad
\|\mathcal E_R h\|_2\le C R^{-3/2}\|h\|_1 .
\]
Indeed, put \(a=\theta(x)\), \(b=\theta(y)\) in the kernel formula. The diagonal term cancels, and the remaining kernel is dominated by \(C|x-y|^{-3}\min(1,|x-y|/R)^2\), whose spatial \(L^2\) norm is \(O(R^{-3/2})\). Young's convolution inequality gives the bound. The identity extends from compactly supported smooth \(h\) to this \(h\) by spatial truncation in \(L^1\).

Sobolev and Hölder give
\[
\|\theta w\|_3\le M^{1/2}(CG)^{1/2},\qquad
\|\theta^3h\|_2\le M^{1/2}(CG)^{3/2}.
\]
In the first term of the kernel identity, pair \(\theta w\) in \(L^3\) with \(S(\theta^2h)\) in \(L^{3/2}\), using \(\|\theta^2h\|_{3/2}\le\|\theta w\|_3^2\). In the second term use the \(L^2\) bound for \(S\). The pressure from the two mixed tensors has unweighted \(L^2\) norm at most \(CLM\). Consequently
\[
\int |w|\,|\theta^3\pi|
 \le C\big(M^{3/2}G^{3/2}+R^{-3/2}M^3+LM^2\big).
\]

Testing the difference equation with \(\theta^4w\) now gives
\[
H_R'+\tfrac{\nu}{2}G^2
 \le 2L H_R+C_{\nu,M,L}R^{-1}(1+G^{3/2}).
\]
Specifically, the diffusion cutoff error is \(O(\nu M^2/R^2)\), using \(\|\Delta\theta^4\|_\infty=O(R^{-2})\) and \(G^2\le2\int\theta^4|\nabla w|^2+CM^2/R^2\). Transport by \(U\) has no cutoff flux because \(U\) is supported where \(\theta=1\). Transport by \(w\) costs \(CR^{-1}\|\theta w\|_3^3\); the interior term involving \(\nabla U\) costs \(2LH_R\). The pressure flux has the preceding bound times \(C/R\) since \(|\nabla\theta^4|\le C\theta^3/R\).

Young's inequality absorbs \(C_{\nu,M,L}G^{3/2}/R\) at cost \(C'_{\nu,M,L}/R^4\). Since \(H_R(0)=0\), Gronwall gives \(H_R(t)\le C_{s,\nu,M,L}/R\) throughout \([0,s]\). On any fixed ball, \(\theta=1\) for all sufficiently large \(R\); letting \(R\to\infty\) gives \(w=0\) there, pointwise by smoothness. Thus \(v=U\) before \(T\), with no estimate uniform in \(s\uparrow T\). On the compact blowup region this forces \(v=u\), contradicting boundedness of the continuous witness on that compact region times \([0,T]\).

The line therefore works as a **sufficient criterion for \(\neg P\)**. The missing step is existence of even one unforced solution with the stated interior blowup and regular annulus. The cutoff and agreement estimates do not produce such a solution. Neither `answer_P` nor `answer_notP` is proved.
