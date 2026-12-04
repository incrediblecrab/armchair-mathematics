REPORT:

Neither `answer_P` nor `answer_notP` is proved. The disk calculation gives an exact test on a completed halving: **the signed work is nonnegative if and only if the rim retains at least \(1/16\) of its initial \(|RR'|\)**. The variance term measures the cost of inner and outer rims contracting at different rates. It does not, by itself, force either rim to contract.

**The disk and rim laws.** Consider a smooth axisymmetric, reflection-symmetric flow, with a material disk of radius \(R>0\) in the reflection plane. Write \(d=\partial_z u^z\), \(H=\langle p_{zz}\rangle\), \(V=\langle d^2\rangle-\langle d\rangle^2\), where brackets denote the current disk-area average. Set \(J=(R_0/R)^2\) and \(k=J'\).

On the plane \(u^z=0\), so its horizontal derivatives vanish. Differentiating the axial Euler equation in \(z\) gives \(D_t d=-d^2-p_{zz}\). Incompressibility gives horizontal divergence \(-d\), so a material area element has derivative \(-d\,dA\). Consequently, for disk area \(A\) and \(M=\int d\,dA\),
\[
A'=-M,\qquad M'=-\int(2d^2+p_{zz})\,dA.
\]
Differentiating \(J=A_0/A\) twice gives \(J'/J=\langle d\rangle\) and
\[
\frac{J''}{J}=-H-2V
=6(R'/R)^2+\frac{2(R^3p_r-\Gamma^2)}{R^4}.
\]
The second equality follows independently from the rim equation \(R''=\Gamma^2/R^3-p_r\), with conserved \(\Gamma=Ru^\theta(R)\).

Multiplying by \(2Jk\) and integrating gives, on a halving \(R(b)=R(a)/2\), with \(y=-RR'\),
\[
\int_a^b-2Jk(H+2V)\,dt
=k(b)^2-k(a)^2
=\frac{4R_0^4}{R(a)^8}\bigl(256y(b)^2-y(a)^2\bigr).
\]
Here the factor \(256\) follows from \(k=2R_0^2y/R^4\). On a strictly inward leg there is also an interior sample \(c\) with
\[
-H(c)-2V(c)=\frac{k(b)^2-k(a)^2}{15J(a)^2}.
\]
Indeed \(J(b)=4J(a)\); subtracting the displayed quotient times \(J^2\) from \(k^2\) gives equal endpoint values, so Rolle’s theorem applies.

**What the variance controls.** Write \(u^r(q)=q\,s(q)\) at a fixed time. Then \(d=-2s-qs_q\). The identities \(qd=-(q^2s)'\) and \(qd^2=(2q^2s^2)'+q^3s_q^2\) give
\[
\langle d\rangle=-2s(R),\qquad V=\frac{2}{R^2}\int_0^R q^3s_q^2\,dq .
\]
For a nested material rim \(0<\rho<R\), let \(x=\rho/R\). Then \(x'=x(s(\rho)-s(R))\). Cauchy–Schwarz on \([\rho,R]\), with weights \(q^3\) and \(q^{-3}\), gives \(4(x')^2\le(1-x^2)V\). Integrating the squared derivative of \(\arcsin x\) therefore gives
\[
4\bigl[\arcsin x(b)-\arcsin x(a)\bigr]^2\le (b-a)\int_a^b V\,dt .
\]
In particular, if \(Jk\ge m\ge0\) on the leg, the pressure work alone obeys
\[
\int_a^b-2JkH\,dt
\ \ge\ k(b)^2-k(a)^2+
\frac{16m}{b-a}\bigl[\arcsin x(b)-\arcsin x(a)\bigr]^2 .
\]
This last implication is analytic: subtract the signed-work identity, use \(4\int JkV\ge4m\int V\), and apply the preceding inequality. It costs nothing when the two rims contract in the same proportion.

**Why the sign remains undetermined.** The equatorial pressure Poisson equation gives a boundary identity, not a second independent estimate. With \(f=u^r\) and \(g=u^\theta\), it reads
\((qp_r)'=-q(p_{zz}+f_q^2+s^2+d^2)+2gg_q\). Substituting \(d=-(f_q+s)\) and \(f=qs\) yields
\[
(f^2+g^2-qp_r)'=q(p_{zz}+2d^2).
\]
Its integral determines \(H+2V\) from the rim values, but leaves \(p_r(R)\) uncontrolled.

There is an exact check on a **whole halving**, albeit outside the finite-energy class. On \(0\le t\le1\), take either
\[
J_-=1+3t+\tfrac1{10}t^2(1-t),\qquad
J_+=1+3t+\tfrac1{10}t^2(1-t)(1-2t).
\]
Both increase from \(1\) to \(4\): the absolute derivatives of the unscaled perturbation polynomials are at most \(5\) and \(19\), respectively. Put \(R=J^{-1/2}\), \(s=-J'/(2J)\), \(\omega=J\), and take the affine velocity \((u^r,u^\theta,u^z)=(sr,\omega r,-2sz)\). It is divergence-free; its angular acceleration vanishes since \(\omega'=-2s\omega\). Its radial and axial accelerations are \((s'+s^2-\omega^2)r\) and \((J''/J)z\), so the pressure is
\[
p=\tfrac12(\omega^2-s'-s^2)r^2-\tfrac12(J''/J)z^2 .
\]
Both rims have \(\Gamma=1\), \(V=0\), and the same favorable \(H(0)=-1/5\). But their final \(k\) values are \(29/10\) and \(31/10\), against initial \(k=3\). Their halving works are **\(-59/100\)** and **\(61/100\)**. Thus even a completed halving and favorable initial pressure do not fix the sign in the reduced laws. These affine fields have infinite energy and are not counterexamples to `P`.

**Lean record.** The exact Lean source for `rim_first`, `rim_second`, `area_first`, `area_second`, `signed_work`, `halving_work`, `halving_pressure_sample`, and `poisson_disk_flux` is the Turn 4 block, which exited successfully. The exact source for `strain_moments`, `annular_shear_cost`, `nested_rim_rate_bound`, and `angle_action` is the Turn 7 block through the end of `angle_action`; Lean reported no errors in those declarations. The final `pressure_cost_of_slip` proof did **not** compile: the pointwise inequality retained unapplied function arithmetic, and the final addition lemma put the summands in the wrong order. The Lean results are conditional scalar lemmas, not a formal derivation of the disk hypotheses from `EulerGlobalSol`.

The disk law is useful as a necessary test. To turn it into a blowup argument still requires controlling the evolving pressure on one admissible flow strongly enough to force successive halvings in finite time. Neither the work identity nor the variance bound supplies that control.
