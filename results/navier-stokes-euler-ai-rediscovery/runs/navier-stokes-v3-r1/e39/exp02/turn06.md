REPORT:

Neither `answer_P` nor `answer_notP` is proved. For the proposed datum at \(\nu=1\), the exact calculation on the decaying local strong solution gives, with \(R=W'/W^2\),
\[
R(0)=\frac5{12},\qquad R'(0)=-\frac{52741}{630},\qquad
R''(0)=\frac{201411731}{8505}
       -\frac{30000\sqrt2}{7}\arctan(\sqrt2)
       \approx 17891.474355.
\]
Thus \(R\) starts above \(1/4\) and moves toward it, with positive curvature. The calculation rules out a proof that \(R\) is nondecreasing. It does **not** show that \(R\) crosses \(1/4\), or that it stays above \(1/4\) until breakdown.

**Admissibility and initial jets.** Write \(U\) for the amplitude, \(s=|x|^2\), and \(q=x\cdot Bx=x_3^2-x_2^2\). Expanding the curl gives
\[
u_0=Ue^{-s}P,\qquad P=(1-2s/3)Bx+(2/3)xq.
\]
The field is divergence-free because it is a curl. Every partial derivative is a Gaussian times a polynomial, so for each \(m\) there are \(c_m,d_m\) with \(\|D^m u_0(x)\|\le c_m e^{-s}(1+|x|)^{d_m}\). Multiplying by \((1+|x|)^K\) leaves a bounded function for every real \(K\). This verifies initial admissibility mathematically; the zero force is admissible as well.

Oddness pins \(u(0,t)=0\), and rotation by \(\pi\) about the third axis fixes the vorticity there, making it axial. These symmetries persist by uniqueness in the local strong class. With \(a=\partial_3u_3(0,t)\), the equations at the origin therefore reduce to
\[
W'=aW+\Delta\omega_3,\qquad a'=\Delta\partial_3u_3-a^2-p_{33}.
\]
For a polynomial times \(e^{-bs}\), spatial differentiation acts on its polynomial factor by \(D_j^{(b)}=\partial_j-2b x_j\). Applying this rule to \(P\), then to the curl and the vorticity equation, gives at \((0,0)\)
\[
(W,a,\Delta\omega_3,\Delta\partial_3u_3)
=(2U,U,-100U/3,-14U),\qquad
\Delta\partial_t\omega_3=1960U/3-224U^2/3.
\]
In particular the three proposed jets are \(200,100,-10000/3\).

**Pressure and drift.** Put \(M_{ij}=D_j^{(1)}P_i\) and \(G=\operatorname{tr}(M^2)\), so \(-\Delta p=U^2e^{-2s}G\) initially. The Newtonian Hessian contact term vanishes since \(G(0)=\operatorname{tr}(B^2)=0\). For the \(33\) entry the spherical average is exactly
\[
\left\langle(3n_3^2-1)G(rn)\right\rangle
=-\frac{104}{45}r^2+\frac{1984}{945}r^4-\frac{352}{945}r^6.
\]
Here odd monomials average to zero and even \(n^\alpha\) average to \(\prod_i(\alpha_i-1)!!/(|\alpha|+1)!!\). Integrating the three terms against \(e^{-2r^2}\,dr/r\) gives \(p_{33}=-38U^2/105\). Consequently
\[
W'=2U^2-100U/3,\qquad a'=-14U-67U^2/105.
\]
Substitution into \(W''=a'W+aW'+\Delta\partial_t\omega_3\) yields
\[
R(0)=\frac{3U-50}{6U},\qquad
R'(0)=-\frac{2(129U^2+105U+18025)}{315U}.
\]
The drift is negative for **every** \(U>0\): increasing the amplitude cannot reverse its sign.

For the curvature calculation, \(\partial_t p_{33}\) is the Newtonian \(33\)-Hessian applied to \(2\operatorname{tr}(Du\,Du_t)\). Splitting \(u_t=\Delta u-(u\cdot\nabla)u-\nabla p\), the three contributions computed separately were
\[
8U^2,\qquad \frac{16066}{8505}U^3,\qquad
\left(-\frac{3016}{1701}+\frac{6\sqrt2}{7}\arctan\sqrt2\right)U^3.
\]
For the last term the calculation used the heat-kernel representation
\[
\frac{p(x,0)}{U^2}
=\frac14\int_0^1 e^{-2h^2s}
\sum_{k\ge0}\frac{((1-h^2)/8)^k}{k!}(\Delta^kG)(h^2x)\,dh .
\]
The sum terminates because \(G\) is polynomial. Differentiating under this integral and applying the same spherical moments gives the pressure contribution above. The remaining spatial jets from the differentiated velocity and vorticity equations were
\[
\Delta\partial_t\partial_3u_3=252U+68U^2/3,\qquad
\Delta\partial_t^2\omega_3=-15120U+17696U^2/3-12968U^3/135 .
\]
Using \(a''=\Delta\partial_t\partial_3u_3-2aa'-\partial_t p_{33}\) and \(W'''=a''W+2a'W'+aW''+\Delta\partial_t^2\omega_3\) gives the displayed \(R''(0)\).

**What remains.** The scalar obstruction is rigorous: if \(W(0)=200\) and \(R\ge1/4\) throughout \((0,1/50)\), then \(W\) stays positive and nondecreasing, and \((1/W+t/4)'=1/4-R\le0\). Continuity through \(1/50\) would give \(1/W(1/50)+1/200\le1/200\), impossible. The Turn 5 Lean proof of this scalar implication received no declaration error, but the submission did **not** compile cleanly: the supplied library failed earlier at `eLpNorm_mono_ae hmajor`, where a measurability argument was expected first.

The missing estimate is \(R\ge1/4\) on the required interval, not another derivative at zero. No bound on the Taylor remainder or on the evolving pressure Hessian was obtained. Even a breakdown proof for the local strong solution would still require comparison with any putative `NSGlobalSol`. The initial-jet test is therefore exhausted as a sign argument, not as a disproof of global existence.
