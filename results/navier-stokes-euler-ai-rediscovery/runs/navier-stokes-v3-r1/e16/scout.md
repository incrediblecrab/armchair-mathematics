**Neither `answer_P` nor `answer_notP` is established.** From memory, the critical-space stability theory does give the proposed Gaussian trial a positive perturbation threshold on the **entire half-line**. The pressure-packet calculation also gives a sign test: making the initial compression growth arbitrarily large by amplifying a fixed remote packet makes the initial derivative of the Riccati ratio **negative**, not positive. These are analytic conclusions, not Lean-verified theorems.

**1. Mild-defect certificates.** Fujita–Kato and Kato are the classical starting points for critical-space mild solutions; Gallagher–Iftimie–Planchon studied stability of global solutions. Chernyshenko–Constantin–Robinson–Titi is a reference specifically for *a posteriori* regularity from approximate solutions, though not for this exact \(L^5\) recurrence. The estimate used here follows from the differentiated Stokes kernel and parabolic fractional integration: the kernel has order \(-4\) in parabolic dimension \(5\), mapping the product space \(L^{5/2}\) into \(L^5\).

For the proposed trial, write \(K=K_\nu>0\) for any valid bilinear constant and \(G=\|g\|_{L^5_x}\). The defect is exactly
\[
d(t)=\epsilon\int_0^t e^{-s}e^{\nu(t-s)\Delta}g\,ds,
\]
because \(g\) is solenoidal and the other forcing terms cancel the trial’s residual. Gaussian scaling gives
\[
\|e^{\nu t\Delta}g\|_{L^5_x}=G(1+4\nu t)^{-17/10}.
\]
Thus Minkowski’s inequality gives \(\|d\|_{L^5_{t,x}}\le |\epsilon|D\), with \(D=G(30\nu)^{-1/5}\).

An explicit threshold in terms of \(K\) is
\[
N=\max\!\left(1,\left\lceil(8K|A|G)^5/5\right\rceil\right),
\qquad \epsilon_0=(8K\,2^N D)^{-1}.
\]
Indeed, \(\|w\|_5^5=|A|^5G^5/5\), so splitting the half-line into \(N\) intervals of equal \(L^5\) mass gives \(W_j\le1/(8K)\). Number the intervals from \(1\) and take \(R_j=2^jD|\epsilon|\). For \(|\epsilon|\le\epsilon_0\), each \(R_j\le1/(8K)\). The nonlinear contribution on interval \(i\) is then at most \(3R_i/8\), so
\[
H_j\le D|\epsilon|+\tfrac12\sum_{i<j}R_i=R_j/2.
\]
The ball test follows, and the contraction factor is at most \(1/2\). This certifies the trial family without assuming \(A\) small. The Prodi–Serrin continuation criterion explains why finite spacetime \(L^5\) controls breakdown of the smooth branch; the ordinary energy estimate with \(f\in L^1_tL^2_x\) controls its energy. **The missing step for \(P\) is finding a passing trial for arbitrary admissible data.**

**2. Remote pressure control.** The relevant tools are the Newtonian pressure representation and the velocity-gradient evolution equation. Vieillefosse’s restricted Euler model is a useful comparison, not a blow-up theorem for Navier–Stokes: it omits precisely the anisotropic pressure Hessian and viscosity that must be controlled here.

For the canonical local strong solution, take \(u_0=c+\lambda b\), where \(c\) is the core and \(b\) the fixed, disjoint symmetrized packet field. The initial local jet is independent of \(\lambda\). Disjoint support eliminates the mixed pressure source. The stated fourth-derivative coefficient is positive for the proposed packet since \(2M_{zz}-M_{xx}-M_{yy}=M_{zz}>0\); continuity preserves the sign in a sufficiently narrow axial cone, and for fixed packet radius the Taylor remainder is \(O(R^{-6})\) against a leading \(R^{-5}\) term. Thus at the origin \(h_t=a+\beta\lambda^2\) with \(\beta>0\).

**The ratio test does not require computing \(p_t\) explicitly.** At time zero the projected equation makes \(u_t\) a polynomial of degree at most two in \(\lambda\). Differentiating it once makes \(u_{tt}\) of degree at most three: its nonlinear terms are bilinear in \(u\) and \(u_t\). Spatial differentiation preserves that degree bound. Consequently, with \(h_0>0\) fixed,
\[
\left.\partial_t\frac{h_t}{h^2}\right|_{(0,0)}
=\frac{h_{tt}}{h_0^2}-\frac{2h_t^2}{h_0^3}
=-\frac{2\beta^2}{h_0^3}\lambda^4+O(|\lambda|^3).
\]
So large amplification gives arbitrarily large instantaneous growth **and an initially deteriorating ratio**. This does not decide persistence. Even a breakdown proof for the local branch would need a comparison argument covering the stated solution class; Leray–Hopf weak–strong uniqueness should not be invoked without checking its energy-inequality hypothesis.

**3. Pressure elimination.** The established result is the Poincaré lemma on a star-shaped domain, with its radial homotopy formula. For the proposed slice lemma, the key identity is
\[
D_x\langle R(sx),x\rangle[h]
=s\langle DR(sx)h,x\rangle+\langle R(sx),h\rangle
=\frac{d}{ds}\bigl(s\langle R(sx),h\rangle\bigr).
\]
Only the second equality uses self-adjointness. Integration from \(0\) to \(1\) gives \(Dp(x)[h]=\langle R(x),h\rangle\), with no condition at spatial infinity. For the time-dependent reduction, the boundary detail is to identify `derivWithin` at zero with the full within-derivative applied to \((0,1)\), **not** with a two-sided time derivative. Smooth parameter integration then only needs local bounds on a compact segment. I have not checked a Mathlib API or compiled a slice lemma.

The general partial results remain Leray–Hopf global finite-energy **weak** existence, Caffarelli–Kohn–Nirenberg partial regularity for suitable weak solutions, and global smooth existence under smallness or additional structural hypotheses. None supplies global smooth existence for these arbitrary data or an admissible counterexample.
