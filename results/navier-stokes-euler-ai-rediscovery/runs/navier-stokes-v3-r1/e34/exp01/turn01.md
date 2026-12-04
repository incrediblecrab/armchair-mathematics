REPORT:

**Conditional result:** the proposed periodic \(H^1\) estimate implies \(P\), using standard strong-solution theory and forced local regularity. The localized periodic force has an \(L^2_tL^2_x\) bound independent of the stopping time \(s<T\). No time derivative of the force, or of the annular pressure, is needed. I did not prove the periodic estimate or either Lean target.

The **unproved hypothesis** is that for every \(\nu,L,H>0\) and \(M_0,K<\infty\), there is a finite \(B(\nu,L,H,M_0,K)\) such that every smooth solution \(w\) on the period-\(L\) torus through time \(s\le H\) satisfies
\[
 \sup_{0\le t\le s}\|w(t)\|_{H^1}\le B(\nu,L,H,M_0,K)
\]
if \(\|w(0)\|_{H^1}\le M_0\) and its smooth force has \(L^2(0,H;L^2)\) norm at most \(K\). A version applying only to solutions already smooth on the *entire* interval of length \(H\) also suffices, as explained below.

**Obtaining a fixed regular annulus.** Take admissible data and their maximal whole-space strong solution \(u\). Suppose its lifespan \(T\) is finite. Admissibility gives initial data in every \(H^k\), and the force estimate in the supplied library gives \(f\in L^1_tL^2_x\cap L^2_tL^2_x\). The strong energy identity yields
\[
 U:=\sup_{t<T}\|u(t)\|_2<\infty,\qquad
 \int_0^T\|\nabla u(t)\|_2^2\,dt<\infty.
\]
Interpolation gives \(u\in L^{10/3}_{t,x}\). With \(N(x)=(4\pi|x|)^{-1}\), choose the canonical pressure
\[
 p=p_N+p_f=(\partial_i\partial_jN)*(u_i u_j)-(\partial_iN)*f_i
\]
with repeated indices summed. Calderón–Zygmund gives \(p_N\in L^{5/3}_{t,x}\); fractional integration gives the same for \(p_f\), since force decay gives \(f\in L^{5/3}_tL^{15/14}_x\) on this finite slab.

Fix \(\rho>0\) with \(\rho^2<T/4\). On backward cylinders of radius \(\rho\) ending at \(T/2<t<T\), the scaled integrals of \(|u|^3+|p|^{3/2}\) tend uniformly to zero as the center goes to spatial infinity: apply Hölder on the fixed-volume cylinders to the preceding integrable tails. The scaled \(L^\infty\) force norm tends to zero there by admissibility. Forced epsilon-regularity therefore bounds \(u\) uniformly on the smaller exterior cylinders. Earlier times are bounded by strong regularity. Consequently there are fixed \(R,M<\infty\) with \(|u(x,t)|\le M\) for \(|x|>R,\ t<T\).

**Annular pressure and acceleration.** Choose bounded concentric annuli \(A\Subset A_1\Subset A_2\) in \(\{|x|>R\}\). Take \(\theta\in C_c^\infty(A_2)\) equal to one on a neighborhood of \(\overline{A_1}\). Split the tensor defining \(p_N\) using \(\theta\) and \(1-\theta\). The near pressure has \(H^1\) norm at most \(C M\|u(t)\|_{H^1}\): apply Calderón–Zygmund to \(\theta u_i u_j\) and its first derivatives. For the far pressure, put \(d=\operatorname{dist}(A_1,\operatorname{supp}(1-\theta))>0\). On \(A_1\) the kernel and its gradient are bounded by \(Cd^{-3}\) and \(Cd^{-4}\), respectively, while \(\|u_i u_j\|_1\le U^2\). Finally \(\|p_f(t)\|_6+\|\nabla p_f(t)\|_2\le C\|f(t)\|_2\). Thus
\[
 \|p(t)\|_{H^1(A_1)}
 \le C_A\bigl(M\|u(t)\|_{H^1}+U^2+\|f(t)\|_2\bigr),
 \qquad p\in L^2(0,T;H^1(A_1)).
\]
In particular, the far-pressure estimate uses no derivative of the flow in the potentially singular core.

Take \(\zeta\in C_c^\infty(A_1)\) equal to one on \(A\). Then \(w=\zeta u\) satisfies
\[
 w_t-\nu\Delta w
 =\zeta(f-u\cdot\nabla u-\nabla p)
   -\nu(2\nabla\zeta\cdot\nabla u+(\Delta\zeta)u)=:g.
\]
Every term is in \(L^2_{t,x}\), using the annular velocity bound for convection. Testing by \(-\Delta w\) gives, for every \(s<T\),
\[
 \nu\int_0^s\|\Delta w\|_2^2
 \le \|\nabla w(0)\|_2^2+\nu^{-1}\|g\|_{L^2((0,T)\times\mathbb R^3)}^2.
\]
Since \(\|D^2w\|_2=\|\Delta w\|_2\) and \(w_t=\nu\Delta w+g\), this proves \(u\in L^2_tH^2(A)\) and \(u_t\in L^2_tL^2(A)\) all the way up to \(T\).

**Solenoidal cutoff and force bound.** Write \(A=\{a<r<b\}\). Choose a radial \(\chi\) equal to one inside \(a\), zero outside \(b\), with transition compactly inside \(A\). On each sphere put \(h(r,\omega,t)=u(r\omega,t)\cdot\omega\); its mean is zero by the divergence theorem. Set
\[
 V=\chi u-r\chi'(r)\nabla_{S^2}\Delta_{S^2}^{-1}h,\qquad \Pi=\chi p,
\]
taking the correction to be zero off the transition. Its tangential divergence in space is \(-\chi'h\), cancelling \(\operatorname{div}(\chi u)\). The sphere operator \(\nabla_{S^2}\Delta_{S^2}^{-1}\) is bounded \(L^\infty\to L^\infty\) by \(W^{2,4}\) elliptic regularity and Sobolev embedding. It maps \(H^j\to H^{j+1}\) and commutes with radial and time differentiation. Since the shell is fixed away from zero, these estimates give
\[
 \|V\|_{L^\infty_{t,x}(A)}\le C_A M,\qquad
 \|V\|_{L^2_tH^2(A)}+\|V_t\|_{L^2_tL^2(A)}
 \le C_A\bigl(\|u\|_{L^2_tH^2(A)}+\|u_t\|_{L^2_tL^2(A)}\bigr).
\]

Periodize \(V,\Pi\) with \(L>2b\). The induced force
\[
 G=V_t+(V\cdot\nabla)V-\nu\Delta V+\nabla\Pi
\]
equals \(f\) in the core and zero outside the outer sphere in the period cell. On the shell all four terms are in \(L^2_{t,x}\); specifically, convection costs at most \(\|V\|_\infty\|\nabla V\|_2\), and the pressure costs at most \(C_\chi\|p\|_{L^2_tH^1(A)}\). Hence \(K:=\|G\|_{L^2((0,T)\times\mathbb T_L^3)}<\infty\). For each \(s<T\), multiply **the force, not the velocity**, by a smooth cutoff in \([0,1]\) equal to one through \(s\) and zero from \((s+T)/2\) onward. Its norm remains at most \(K\), it extends smoothly by zero through \(T\), and \(V\) solves the resulting periodic problem through \(s\). The periodic estimate now bounds \(\|V(s)\|_{H^1}\) independently of \(s\).

There is no need to assume periodic continuation past \(s\) even under the full-interval version of the hypothesis. For \(T/2<s<T\), set \(z=\tau+s-T\) on \(0\le\tau\le T\) and use the padded trajectory \(V(\phi(z))\), with pressure \(\Pi(\phi(z))\). Choose fixed smooth \(\phi\) equal to \(T/8\) for \(z\le T/8\) and to \(z\) for \(z\ge T/4\), interpolating within \([T/8,T/4]\). Its force is \(G(\phi(z))+(\phi'(z)-1)V_t(\phi(z))\). The padding uses only a fixed compact early interval of smooth fields; on the rest the force is the translated \(G\). Thus the norms are uniformly bounded on intervals of *exactly* length \(T\), the initial field is fixed, and the terminal field is \(V(s)\).

**Continuation.** Periodic Sobolev embedding gives \(u=V\in L^\infty_tL^6(B_a)\). This excludes a core singular point by the local Serrin criterion, since \(2/\infty+3/6=1/2<1\). For a direct whole-space restart, the exterior contributes at most \(M^4U^2\) to \(\|u(t)\|_6^6\), so the global \(L^6\) norm is uniformly bounded too. Testing by \(-\Delta u\) and using \(\|\nabla u\|_3\le C\|\nabla u\|_2^{1/2}\|\Delta u\|_2^{1/2}\) yields
\[
 \frac{d}{dt}\|\nabla u\|_2^2
 \le C\nu^{-3}\|u\|_6^4\|\nabla u\|_2^2+C\nu^{-1}\|f\|_2^2 .
\]
Gronwall and \(H^1\) continuation contradict finite \(T\). For the resulting global strong solution, the energy identity gives \(\|u(t)\|_2\le\|u_0\|_2+\int_0^\infty\|f(t)\|_2\,dt\), so one plus the square of this bound is a strict energy bound as required in `NSGlobalSol`.

This establishes the conditional reduction analytically. The missing step is the periodic estimate itself: energy control gives \(L^2_tH^1_x\), not the required \(L^\infty_tH^1_x\). Neither `answer_P` nor `answer_notP` is proved.
