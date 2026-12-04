REPORT:

The rescaling argument gives an **informal forced sequential continuation criterion**: if the smooth finite-energy mild branch breaks down at a finite time \(T\), then \(\|u(t)\|_3\to\infty\) as \(t\uparrow T\). In particular, both the zero terminal trace and the nonzero concentration can be justified for the *same* extracted limit. This does not prove `answer_P` or `answer_notP`: admissibility does not give the bounded-\(L^3\) sequence needed to start the argument.

**Uniform remainder estimate.** Suppose \(\|u(t_n)\|_3\le M\), \(t_n\uparrow T\). Write \(r_n=\sqrt{T-t_n}\) and, about a putative singular center \(c\), set
\[
 U_n(y,s)=r_nu(c+r_ny,T+r_n^2s),\qquad
 F_n(y,s)=r_n^3f(c+r_ny,T+r_n^2s),\qquad -1\le s<0.
\]
Let \(F_2=\sup_{0\le t<T}\|f(t)\|_2\), finite by `force_slice_L2_bound`. Then \(\|F_n\|_{L^\infty_sL^2_y}\le r_n^{3/2}F_2\), and the zeroth-order force decay gives \(\|F_n\|_\infty=O(r_n^3)\).

For \(g=U_n(-1)\), let \(h=\mathbb P(g1_{|g|>1})\), \(l=\mathbb P(g1_{|g|\le1})\), with \(\mathbb P\) the Leray projection. Then \(g=h+l\), \(\|h\|_2^2\le M^3\), and \(\|l\|_4\le K:=\|\mathbb P\|_{4\to4}M^{3/4}\). Put \(A_n=e^{\nu(s+1)\Delta}l\) and \(W_n=U_n-A_n\). Thus \(\sup_s\|A_n(s)\|_4\le K\). Writing \(E=\|W_n\|_2^2\), \(D=\|\nabla W_n\|_2^2\), testing the remainder equation by \(W_n\) gives
\[
 \tfrac12 E'+\nu D
 \le C K E^{1/8}D^{7/8}+K^2D^{1/2}+\|F_n\|_2 E^{1/2}.
\]
Indeed, transport of \(W_n\) by \(U_n\) cancels; integration by parts in the remaining transport term costs \((\|W_n\|_4K+K^2)\|\nabla W_n\|_2\). The estimate extends down to \(s=-1\) by \(L^2\) continuity: for each individual \(n\), both pieces of the split are in \(L^2\), even though their original sum has no uniform \(L^2\) bound.

Young's inequality with exponents \(8/7,8\) absorbs the first term at cost \(\nu D/4+C\nu^{-7}K^8E\). Absorbing the second at cost \(\nu D/4+K^4/\nu\) gives
\[
 E'+\nu D\le bE+2K^4/\nu+r_n^3F_2^2,\qquad b=1+C\nu^{-7}K^8.
\]
Integration with factor \(e^{-b(s+1)}\) yields, uniformly up to the open terminal endpoint,
\[
 E(s)+\nu\int_{-1}^s D(\sigma)\,d\sigma
 \le e^b\bigl(M^3+2K^4/\nu+r_n^3F_2^2\bigr).
\]

**Compactness, including pressure.** Energy interpolation bounds \(W_n\) in both \(L^{10/3}_{s,y}\) and \(L^{8/3}_sL^4_y\). Hence \(U_n\otimes U_n\) is bounded in \(L^{4/3}_sL^2_y\). The projected equation
\[
 \partial_sW_n=\nu\Delta W_n-\mathbb P\operatorname{div}(U_n\otimes U_n)+\mathbb PF_n
\]
bounds \(\partial_sW_n\) in \(L^{4/3}_sH^{-1}_y\). On each ball, Aubin–Lions gives strong \(L^2\) convergence; interpolation with \(L^{10/3}\) gives strong \(L^3\) convergence. Heat smoothing makes \(A_n\) locally smoothly precompact on \([-1/2,0]\). After diagonal extraction, \(U_n\to U=W+A\) strongly in \(L^3(B_R\times(-1/2,0))\) for every \(R\), not just on windows bounded away from zero.

Use the canonical mild-branch pressure
\[
 p_n=\sum_{i,j}R_iR_j(U_{n,i}U_{n,j})+\Delta^{-1}\operatorname{div}F_n .
\]
The force pressure tends to zero in \(L^\infty_sL^6_y\) by the homogeneous Sobolev inequality and the \(L^2\) gradient bound. For the quadratic pressure, truncate the input to \(B_L\), \(L>2R\). The truncated outputs converge strongly in \(L^{3/2}\) by Calderón–Zygmund boundedness. On \(B_R\) the omitted output is bounded pointwise, uniformly in time, by
\[
 C\bigl(L^{-3}\|W_n\|_2^2+L^{-3/2}\|A_n\|_4^2\bigr).
\]
Here the off-support kernel is \(O(|y|^{-3})\); use its tail supremum against \(|W_n|^2\) and its tail \(L^2\) norm against \(|A_n|^2\). The same estimate holds for the limit. Thus \(p_n\to p=\sum R_iR_j(U_iU_j)\) strongly in local \(L^{3/2}\) on the same window. The limit is unforced and suitable: the cubic and pressure fluxes in the local energy identity converge in \(L^1_{\rm loc}\), the force term vanishes, and gradient dissipation is lower semicontinuous.

**Zero terminal trace.** In physical variables the smooth-branch energy identity gives \(N=\sup_{t<T}\|u(t)\|_2<\infty\). For any compact smooth vector test \(\phi\), the projected equation bounds the absolute time derivative of its pairing with \(u\) by
\[
 \nu N\|\Delta\phi\|_2+N^2\|\nabla\mathbb P\phi\|_\infty+F_2\|\phi\|_2.
\]
Thus there is a distributional terminal trace \(u_T\); weak \(L^3\) extraction at \(t_n\) identifies it with an \(L^3\) function. The trace of each rescaling therefore satisfies
\[
 \|U_n(0)\|_{L^3(B_R)}^3=\int_{B(c,r_nR)}|u_T|^3\longrightarrow0.
\]
The step transferring this to \(U\) is **time equicontinuity**, not space-time strong convergence alone. The bound on \(\partial_sW_n\) gives a pairing modulus \(C\|\phi\|_{H^1}|s-s'|^{1/4}\); the heat part adds at most \(\nu K\|\Delta\phi\|_{4/3}|s-s'|\). Consequently the pairings converge up to \(s=0\): every uniformly convergent scalar subsequence is identified on the open interval by space-time convergence and at zero by the shrinking-ball estimate. In particular \(U(0)=0\) distributionally.

**Nonzero concentration.** Write \(Q_\rho=B_\rho\times(-\rho^2,0)\). Use the bounded-force suitable-solution epsilon-regularity theorem: on the unit cylinder, sufficiently small cubic velocity integral, \(3/2\)-power pressure integral, and \(L^\infty\) force imply bounded velocity on the half cylinder. At each fixed \(0<\rho<1/2\), the unit-rescaled force costs at most \(\rho^3\|F_n\|_\infty\to0\). Since boundedness on \(Q_{\rho/2}\) for even one \(U_n\) would make \((c,T)\) regular, strong convergence gives
\[
 \int_{Q_\rho}(|U|^3+|p|^{3/2})\ge\epsilon_\nu\rho^2 .
\]
This cannot be a pressure-only signal. Fix \(0<a<1/2\) and split the limit quadratic pressure at \(B_a\). For \(\rho<a/2\), the near pressure costs at most \(C\int_{Q_a}|U|^3\) in the \(3/2\)-power integral. The far pressure is bounded on \(B_{a/2}\) by a finite \(H_a\) from the kernel estimate above. Hence
\[
 \epsilon_\nu\rho^2\le C\int_{Q_a}|U|^3+C\rho^5H_a^{3/2}.
\]
Choosing \(\rho\) small at fixed \(a\) proves \(\int_{Q_a}|U|^3>0\) on **every** such terminal cylinder.

**Rigidity and scope.** The standard unforced backward-uniqueness argument now applies. In detail, on the terminal window \(U\in L^{10/3}_{s,y}+L^4_{s,y}\) and \(p\in L^{5/3}_{s,y}+L^{20/11}_{s,y}+L^2_{s,y}\), by the three quadratic products of \(W,A\). Their spatial tails give uniformly small epsilon-regularity integrals on fixed-radius exterior cylinders. Unforced interior regularity therefore bounds velocity and its spatial derivatives in an exterior terminal strip. There the vorticity satisfies
\[
 |(\partial_s-\nu\Delta)\omega|\le C(|\nabla\omega|+|\omega|).
\]
Its terminal value there is zero by the distributional trace and the interior spatial derivative bounds. Escauriaza–Seregin–Šverák backward uniqueness gives zero exterior vorticity on a terminal strip.

By suitable-solution partial regularity, almost every time in that strip has no singular spatial point. At each such time a finite interior cover and the exterior bound give a smaller regular strip with globally bounded velocity. There the solution is spatially analytic by unforced mild smoothing: bounded velocity together with the uniform \(L^2+L^4\) decomposition gives a uniform \(L^4\) bound, and the projected equation gives the mild formula from an earlier regular slice. Thus zero exterior curl implies zero curl everywhere on that slice. The divergence-free velocity is then harmonic and in \(L^2+L^4\), hence zero by the mean-value inequality on expanding balls. This makes \(U=0\) almost everywhere on a terminal strip, contradicting the concentration estimate.

For the original mild branch, a finite breakdown cannot occur solely at spatial infinity: on \((T/2,T)\) the energy class gives \(u\in L^3_{t,x}\), quadratic pressure in \(L^{3/2}_{t,x}\), and force pressure in \(L^\infty_tL^6_x\). Choose a fixed cylinder radius small enough for the bounded force, then use these spatial tails for exterior epsilon-regularity. If there were no finite singular center either, a finite interior cover would bound velocity up to \(T\), allowing an \(L^4\) restart.

The unresolved step is **producing even one bounded-\(L^3\) late sequence for arbitrary admissible data**. The energy estimate only gives \(\int_0^T\|u(t)\|_3^4\,dt<\infty\), compatible with divergence at every late time, for example at a logarithmic rate. Thus this line closes the conditional endpoint reduction but neither proves global existence nor supplies data excluding every global witness. No new Lean proof of either target was obtained.
