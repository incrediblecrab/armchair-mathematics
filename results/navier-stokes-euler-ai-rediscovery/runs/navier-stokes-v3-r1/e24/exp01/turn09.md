REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an obstruction to a convergent core: **the stream function cannot belong to any finite-dimensional space of axial modes invariant under \(\partial_z^2\)**. This excludes every polynomial in \(z\), of arbitrary degree with analytic coefficients in \(s\), and every finite axial Fourier sum. The obstruction allows a tilted positive-definite Hessian and does not require resonance. It does not exclude a general analytic germ.

**Normalization.** Put \(u=s/s_0\), \(y=\sqrt{2/s_0}\,z\), and write \(h(u,y)=\psi(s,z)\). The center is \((1,0)\). Necessarily \(M\ne0\): otherwise the weighted-area identity has zero right-hand side and nonzero left-hand side on small positive levels. Set
\[
d=-\mu/M,\qquad a=-s_0\mu M/2,\qquad F=-\mu b s_0^2.
\]
The PDE and the two area identities become
\[
u h_{uu}+h_{yy}=a(1-dh)-Fu,\qquad
|D_c|=\tau c,\qquad
\frac{d}{dc}\int_{D_c}\frac{du\,dy}{u}=\frac{\tau}{1-dc},
\]
where \(\tau>0\) is the period for \((\dot u,\dot y)=(h_y,-h_u)\). Also \(a-F=\operatorname{tr}D^2h(1,0)>0\).

**Continuation for finite axial mode spaces.** Enlarge the mode space to include the constant function. In a basis of this space the coefficient vector \(v(u)\) satisfies
\[
u v''=v_0+u v_1+K v
\]
for constant vectors and a constant matrix. The axial basis functions extend to all real \(y\), since their second derivatives are constant linear combinations of the basis functions. The coefficient ODE extends \(v\) to every \(u>0\). Moreover \(v\) is bounded down to \(u=0\): Taylor's integral formula backwards from \(1\), using \((w-u)/w\le1\) for \(u\le w\le1\), gives
\[
\|v(u)\|\le C+\|K\|\int_u^1\|v(w)\|\,dw.
\]
Gronwall gives boundedness, then the ODE gives \(v'=O(1+|\log u|)\). Consequently there is an analytic axial function \(H\) such that, uniformly on compact \(y\)-intervals,
\[
h(u,y)=H(y)+O\bigl(u(1+|\log u|)\bigr).
\]
The same estimate holds after any fixed number of axial differentiations.

Continue the nested regular level ovals about the center to their maximal interval \(0<c<c_*\) in \(u>0\). Both area identities persist: regular ovals vary analytically by the flow of \(\nabla h/|\nabla h|^2\), so their area derivatives are analytic, and the weighted identity can be continued after multiplication by \(1-dc\). In particular \(1-dc>0\) throughout the interval. The endpoint \(c_*\) is finite. Indeed \(h\) is bounded on the segment \(0<u\le1,\ y=0\). An oval of level above that bound could not separate its center from points arbitrarily close to \(u=0\) on the segment.

Dividing the PDE by \(u\) and integrating over \(D_c\) gives the useful exact flux identity
\[
\int_0^\tau \left(\dot y^2+\frac{\dot u^2}{u}\right)dt=(a-F)\tau c.
\]
Here the divergence on the left before integration is \(h_{uu}+h_{yy}/u\); its boundary flux is the displayed time integral. On the right, the weighted-area identity gives \(\int_{D_c}(1-dh)/u=\tau c\). Thus the oscillations of both \(y\) and \(2\sqrt u\) are bounded by \(\tau\sqrt{(a-F)c}\), by Cauchy–Schwarz. Since each oval encloses \((1,0)\), all the disks lie in one bounded rectangle.

Some sequence of ovals approaching \(c_*\) must have minimum \(u\) tending to zero. Otherwise the ovals stay in a compact subset of \(u>0\). There the Hamiltonian vector field has bounded derivative, say \(L\). If its speed tends to zero at points on a sequence of ovals, the speed on each full orbit is at most \(e^{L\tau}\) times its speed at the chosen point. The diameters would tend to zero, contradicting \(|D_c|\to\tau c_*>0\). With the speed bounded below instead, the normal flow continues the ovals uniformly past \(c_*\), also impossible.

**Contradiction at the axis.** On the common rectangle, \(|\dot u|=|h_y|\le C\). An oval with minimum \(u=m\) reaches \(u\ge1\), so integrating \(|(\log u)^{\boldsymbol{\cdot}}|\le C/u\) gives
\[
\frac{\tau}{1-dc}=\int_0^\tau\frac{dt}{u(t)}\ \ge\ C^{-1}\log(1/m).
\]
Hence \(d>0\) and \(c_*=1/d\). Integrating the weighted-area identity now gives
\[
\int_{D_c}\frac{du\,dy}{u}=-\frac{\tau}{d}\log(1-dc)\longrightarrow\infty.
\]

First suppose \(H\not\equiv c_*\). Put \(\epsilon(u)=C' u(1+|\log u|)\) for small \(u\), large enough to bound \(|h(w,y)-H(y)|\) throughout the rectangle for \(0<w\le u\). Every \((u,y)\) in the union of the disks must satisfy \(|H(y)-c_*|\le\epsilon(u)\). The upper bound follows from \(h(u,y)<c_*\). If \(H(y)<c_*-\epsilon(u)\), the entire segment \((w,y)\), \(0<w\le u\), has supremal \(h\)-value strictly below \(c_*\). Choose a larger disk containing \((u,y)\) whose boundary level exceeds that supremum. The segment cannot cross its boundary, contradicting compact containment of that disk in \(u>0\).

On the bounded axial interval the zeros of \(H-c_*\) are finite. If there are any, let \(N\) be their maximum multiplicity. The allowable axial length at \(u\) is then \(O(\epsilon(u)^{1/N})\), by the Taylor expansion at each zero; if there are none it is zero for small \(u\). Since \(\int_0^\delta \epsilon(u)^{1/N}\,du/u<\infty\), the union of the disks has **finite** weighted area, a contradiction.

It remains to consider \(H\equiv c_*\). Now \(1-dH=0\) and \(H''=0\), so the constant part of the coefficient ODE vanishes at \(u=0\): \(v_0+K v(0)=0\). The estimate on \(v-v(0)\) therefore gives \(v''=O(1+|\log u|)\), which is integrable. Thus \(v'\) is bounded and \(v-v(0)=O(u)\). As \(H\) is constant, \(h_y=O(u)\). This bounds \(|(\log u)^{\boldsymbol{\cdot}}|\) uniformly on the ovals. In the fixed time \(\tau\), an orbit can no longer go from \(m\to0\) to \(u=1\). This is the final contradiction.

**What remains open on this line.** A universal finite-order jet contradiction is not available: the anisotropic example \(s_0=1/2,\ M=1,\ \mu=-5,\ b=1/2,\ k=2\), with quadratic part \(x^2/4+y^2\) in \(x=s-s_0,\ y=z\), admits a formal jet to every order. The reason is triangularity, not just the successful computation through degree 24. At each degree the PDE leaves both flat harmonic coefficients free. On the reflection-symmetric branch, at step \(n\ge2\) the weighted difference fixes the real harmonic coefficient of degree \(2n-1\); the period then fixes the one of degree \(2n\). Their multipliers from radial Lagrange inversion are respectively \(2n\langle x\operatorname{Re}w^{2n-1}\rangle\) and \(-n\langle\operatorname{Re}w^{2n}\rangle\), where \(w=x+iy=2\cos\theta+i\sin\theta\) on the normalized ellipse. Writing \(w=(3e^{i\theta}+e^{-i\theta})/2\) gives the two means as \(2\binom{2n-1}{n}(3/4)^{n-1}\) and \(\binom{2n}{n}(3/4)^n\), both nonzero. Reflection sets the imaginary coefficients to zero as a branch choice, not as a necessary condition.

The finite-mode route is therefore dead, while the formal branch has no established convergence bound. The continuation argument does not apply to an arbitrary local analytic germ: such a germ need not extend across the bounded rectangle in \(u>0\), much less have the controlled axial trace used above. No general core or Navier–Stokes counterexample follows.
