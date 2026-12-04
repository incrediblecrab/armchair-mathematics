Neither `answer_P` nor `answer_notP` is established here. A proof of `P` would in particular settle global smooth existence for unforced three-dimensional Navier–Stokes with divergence-free Schwartz data. Of the proposed attacks, the strain-layer estimate does give a conditional continuation criterion. For the proposed counterexample, an informal calculation gives **negative initial drift**: \((W'/W^2)'(0)=-52741/630\). Neither result is a Lean proof.

**1. Strain layers.** The closest literature is the work of Neustupa–Penel and Evan Miller on the positive part of the middle strain eigenvalue. The known critical criterion uses \(\lambda_2^+\in L_t^pL_x^q\), with \(2/p+3/q=2\) and \(q>3/2\). The identity behind it is the integrated strain–vorticity identity associated with Betchov. For a sufficiently regular, decaying strong solution, writing \(X=\|S\|_2^2\) and \(S_f=\operatorname{sym}\nabla f\), it gives
\[
X'+2\nu\|\nabla S\|_2^2=-4\int\det S+2\int S:S_f.
\]
The proposed matrix bound has the stated constant: when \(\lambda_2>0\), use \(2(-\lambda_1)\lambda_3\le\lambda_1^2+\lambda_3^2\); when \(\lambda_2\le0\), the left side of \(-4\det S\le2\lambda_2^+|S|^2\) is nonpositive.

For a layer \(D\) with line-intersection length at most \(d\) parallel to \(e\), integrate \(\sup |g|^2\le\|g\|_2\|g'\|_2\) along those lines and apply Cauchy–Schwarz in the transverse variables. This yields \(\int_D|S|^2\le d\|S\|_2\|\partial_e S\|_2\), so the direction really can change between layers. With \(A=\sum_k h_kd_k\), where \(h_k\) is the upper height of layer \(k\), the force term can be kept **without estimating a derivative of the force**: \(2\int S:S_f=-\int\Delta u\cdot f\) and \(\|\Delta u\|_2=\sqrt2\|\nabla S\|_2\). Young’s inequality therefore gives
\[
X'\le C\nu^{-1}A^2X+C\nu^{-1}\|f\|_2^2.
\]
Gronwall and local \(H^1\) continuation give the proposed criterion; the test layer contributes \(1/(s|\log s|^{2\gamma})\) to \(A^2\), integrable for \(\gamma>1/2\). Grujić’s one-dimensional sparseness criteria are relevant prior art, but use local sparseness at analyticity scales. I do not know a theorem that bounds this particular \(A\) along every flow.

**2. The Gaussian vortex.** For the decaying local strong solution, the relevant nonlocal tool is the Calderón–Zygmund pressure formula \(p_{33}=R_3R_3\,\mathrm{tr}((\nabla u)^2)\). Here is my hand calculation, separate from the literature results. Write \(U=100\), \(r=|x|\), and \(Q=x_3^2-x_2^2\). Expanding the curl gives
\[
u_0=Ue^{-r^2}\big[(1-2r^2/3)Bx+(2/3)xQ\big].
\]
This verifies Schwartz decay and, with the curl representation, admissibility. Its jets give \(W=2U,\ a=U,\ \Delta\omega_3=-100U/3\) at the origin.

For a reproducible pressure check, put \(h=2r^2/3\). The spherical **average** of \((3n_3^2-1)\mathrm{tr}((\nabla u_0(rn))^2)/(U^2e^{-2r^2})\) is
\[
-52h/15+496h^2/105-44h^3/35.
\]
The contact term of the Hessian kernel vanishes because \(\mathrm{tr}(B^2)=0\). Integrating the displayed polynomial against \(e^{-2r^2}\,dr/r\) gives \(p_{33}(0,0)=-38U^2/105\). Differentiating the vorticity equation gives \(\Delta\partial_t\omega_3(0,0)=1960U/3-224U^2/3\); together with \(a'=-14U-U^2-p_{33}\), this yields
\[
(W'/W^2)(0)=5/12,\qquad (W'/W^2)'(0)=-52741/630.
\]
Thus the ratio initially moves **toward** the proposed lower threshold. Its derivative at zero does not show that it crosses \(1/4\), or that it stays above it. A separate caution is that standard weak–strong uniqueness is a theorem for an energy-inequality class: `NSGlobalSol` states a uniform energy bound, not that inequality. A comparison argument must justify the hypotheses it uses.

**3. Normalization.** The proposed reduction is the classical Navier–Stokes scaling, not a small-data regularity theorem. Initial \(L^2\) finiteness follows from the zeroth decay bound with \(K=3\). For the force, the supplied spatial majorant gives continuity of the slices in \(L^2\) by dominated convergence on the closed half-line; `force_slice_L2_bound` then gives \(\int_0^\infty\|f(t)\|_2\,dt\le A_f/2\) for its bound constant \(A_f\). If the original budget is \(D\), spatial change of variables gives \(\|w_0\|_2=\|u_0\|_2/(\nu\sqrt b)\); the time substitution gives exactly the same multiplier for the integrated force norm. Thus \(b=(1+D/\nu)^2\) suffices. The dilation and its inverse preserve the closed half-space, as required for the within-derivative chain rule. In contrast, \(\|w_0\|_3=\|u_0\|_3/\nu\), independent of \(b\): scaling cannot put arbitrary data into Kato’s small-\(L^3\) regime.

The established general results stop short at distinct places: Leray–Hopf gives global finite-energy **weak** solutions; Caffarelli–Kohn–Nirenberg gives partial regularity for suitable weak solutions but does not exclude a single singular point; Prodi–Serrin and the Escauriaza–Seregin–Šverák \(L_t^\infty L_x^3\) endpoint give continuation **assuming** critical control. None supplies the missing layer bound or a breakdown example for the stated admissible data.
