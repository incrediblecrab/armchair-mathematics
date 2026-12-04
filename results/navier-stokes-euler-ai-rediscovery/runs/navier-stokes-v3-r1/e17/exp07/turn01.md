REPORT:

I obtained a **level-torque obstruction for corotating waves**. Suppose the angular momentum \(L=rU_\theta\) of the smooth compact axisymmetric steady Euler core has a positive global maximum \(M\) on a single ring, with negative definite meridional Hessian there. For any smooth periodic linearized wave of azimuthal number \(k\ne0\) corotating with that ring, its pressure torque is \(o(|\{L>a\}|)\) as \(a\uparrow M\). The required inward flux is asymptotic to a **strictly positive** constant times \(|\{L>a\}|\). Thus no fixed amplitude works, without assuming the wave has a periodic displacement.

In fact the calculation excludes other frequencies too, with one explicit possible exception. Neither `answer_P` nor `answer_notP` follows.

**Level measurement.** Write \(D_a=\{L>a\}\), \(m=rW_\theta\), and use the decaying linearized pressure \(\pi=\sum_{ij}R_iR_j(U_iW_j+W_iU_j)\). The angular equation is
\[
(\partial_\tau+U\cdot\nabla)m+W\cdot\nabla L=-\partial_\theta\pi.
\]
At a positive regular level, multiply by \(m\delta_\epsilon(L-a)\), integrate, and average over a period. The transport term vanishes since \(\operatorname{div}U=0\) and \(U\cdot\nabla L=0\). Angular integration by parts and coarea then give the measured torque
\[
Q(a)=\operatorname{avg}\int_{L=a}\frac{\pi\,\partial_\theta m}{|\nabla L|}\,dS
=\operatorname{avg}\int_{L=a}\frac{mW\cdot\nabla L}{|\nabla L|}\,dS
=-\operatorname{avg}\int_{D_a}W\cdot\nabla m.
\]
The minus sign is because the outward normal of \(D_a\) is \(-\nabla L/|\nabla L|\).

In the similarity balance of the proposed ansatz, the required value is
\[
J(a)=\nu\int_{L=a}|\nabla L|\,dS
+\tfrac12\int_{D_a}\big[\gamma L-3(L-a)\big].
\]
Indeed, integrating the mean angular balance over \(D_a\), the wave divergence contributes \(-Q(a)\), and the similarity drift contributes \(\frac12\int_{D_a}(\gamma L+y\cdot\nabla L)\). Integrating \(y\cdot\nabla(L-a)\) gives the displayed factor \(-3\). The viscous term is \(\nu(\Delta L-2L_r/r)\); the radial correction integrates to zero because its meridional integral is proportional to \(\int\partial_r(L-a)_+\,dr\,dz=0\). A solenoidal mean correction contributes zero: \(U\) is tangent to the boundary and \(L-a\) vanishes there.

Let \(s_0=(r_0,z_0)\) be the maximizing meridional point and \(H=D^2_{r,z}L(s_0)<0\). All levels sufficiently close to \(M\) from below are regular. Since \(\int_{L=a}|\nabla L|=-\int_{D_a}\Delta L\) and \(L_r(s_0)=0\),
\[
\lim_{a\uparrow M}\frac{J(a)}{|D_a|}
=-\nu\,\operatorname{tr}H+\frac{\gamma M}{2}>0.
\]

**Torque calculation at the ring.** Put \(B=(U_r,U_z)\), \(A=DB(s_0)\), and \(\Omega=L/r^2\). The first integral \(B\cdot\nabla L=0\) gives \(B(s_0)=0\) by differentiation and invertibility of \(H\). Its quadratic Taylor term gives \(A^TH+HA=0\). Thus \(\operatorname{tr}A=0\) and \(A^2=-(\det A)I\).

Use complex cylindrical-component amplitudes with phase \(e^{i(k\theta-\omega\tau)}\), taking real parts for the physical wave. Denote the meridional velocity amplitude by \(b\), the amplitude of \(m\) by \(h\), and put \(g=\nabla_{r,z}h(s_0)\), \(\sigma=\omega-k\Omega(s_0)\). The angular equation in amplitudes is
\[
\big[B\cdot\nabla+i(k\Omega-\omega)\big]h+b\cdot\nabla L=-ik\widehat\pi.
\]
At the ring the meridional momentum equation gives
\[
\nabla_{r,z}\widehat\pi=-(A-i\sigma I)b+(2\Omega/r_0)h\,e_r.
\]
Differentiate the angular equation and substitute this pressure gradient. Since \(\nabla\Omega(s_0)=-(2\Omega/r_0)e_r\), the two terms in \(h\,e_r\) cancel, leaving
\[
(A^T-i\sigma I)g=ik(A-i\sigma I)b-Hb. \tag{1}
\]
The limiting measured torque per unit volume is \(-\tfrac12\operatorname{Re}(b^\dagger g)\): this follows from the volume formula for \(Q\), shrinking to the ring and averaging in \(\theta\). The azimuthal contribution has zero real part since it is \(ik|h|^2/r_0^2\).

Whenever \(b=(A+i\sigma I)d\), equation (1) gives
\[
b^\dagger g
=ik(\sigma^2-\det A)|d|^2-d^\dagger HA d-i\sigma d^\dagger H d.
\]
Every term is purely imaginary, the middle one because \(HA\) is real skew-symmetric. This proves zero limiting torque if \(\sigma^2\ne\det A\). In particular it covers **corotation** \(\sigma=0\) when \(A\ne0\): skew-adjointness for the positive metric \(-H\) makes a nonzero two-dimensional \(A\) invertible. If \(A=0=\sigma\), (1) instead gives \(Hb=0\), hence \(b=0\), with the same conclusion.

Even at \(\sigma^2=\det A>0\), nonzero limiting torque requires the additional tuning
\[
k\sigma=\frac{\det H}{\operatorname{tr}H}.
\]
Indeed, take \(Ae=-i\sigma e\) and decompose \(b=b_++s e\), where \(Ab_+=i\sigma b_+\). The eigenspaces are \(H\)-orthogonal. Multiplying (1) by \(e^\dagger\) yields \(s(2k\sigma |e|^2-e^\dagger H e)=0\). In an orthonormal basis with \(H=\operatorname{diag}(-h_1,-h_2)\), skew-adjointness gives \(|e_1|^2:|e_2|^2=h_2:h_1\), so \(e^\dagger H e/|e|^2=2\det H/\operatorname{tr}H\). Absent the stated tuning, \(s=0\) and \(b_+\) is in the range of \(A+i\sigma I\), as required.

**Two-level consequence.** In every excluded case, \(Q(a)/J(a)\to0\). If \(Q\) vanishes throughout a top interval, any level there has zero torque against positive demand. Otherwise choose a regular \(a_1\) there with \(Q(a_1)\ne0\), then a higher regular \(a_2\) with \(|Q(a_2)/J(a_2)|<|Q(a_1)/J(a_1)|/2\). Multiplying the wave by an amplitude multiplies both measured torques by the same squared amplitude, so it cannot match both demands.

This rules out the tested frequency class even if it is genuinely resonant on a band. The doubly tuned frequency and cores without the isolated nondegenerate maximizing ring remain untested; failure of this wave ansatz is not a Navier–Stokes counterexample.
