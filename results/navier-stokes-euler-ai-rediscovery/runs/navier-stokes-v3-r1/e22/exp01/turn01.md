REPORT:

The proposed core admits **no smooth stationary azimuthal-number-2 mode with positive limiting torque**. The closed-orbit equation forces the two complex ring amplitudes that enter the torque to be in quadrature. Consequently \(\lim_{a\uparrow1}J(a)/|\{L>a\}|=0\), whereas the required value is \(8\nu+\gamma/2>0\). This rules out the proposed transport mechanism on this core; it proves neither `answer_P` nor `answer_notP`.

**Closed-orbit solvability.** Write \(\mu=L'(\psi)\), \(Q=\operatorname{curl}W-\mu W\), and use complex mode amplitudes with factor \(e^{2i\theta}\). From \(V\times Q=\nabla B\) one gets \(VB=0\). The azimuthal component gives a second exact identity:
\[
Q\psi=\partial_\theta B,
\]
because \(V_z=\psi_r/r\) and \(V_r=-\psi_z/r\). In particular \(Q\psi\) is constant on each \(V\)-orbit, since \(V\) commutes with \(\partial_\theta\).

Let \(T(\psi)\) be the full closed-orbit period and \(\langle\cdot\rangle_V\) the time average over one orbit. Since \(\operatorname{div}W=\operatorname{div}V=0\), taking the curl of \(V\times Q=\nabla B\) gives
\[
[V,Q]=V\operatorname{div}Q=-\mu'(W\psi)V.
\]
Normalize the period by setting \(Y=TV/(2\pi)\). Then
\[
[Y,Q]=-\left(\mu'W\psi+\frac{T'}T Q\psi\right)Y.
\]
The time-\(2\pi\) flow of \(Y\) is the identity on the regular tori. Integrating the derivative of the pullback of \(Q\) under this flow therefore gives zero. Since \(Y\) is invariant under its flow, this yields the necessary solvability condition
\[
\boxed{\displaystyle
\mu'\langle W\psi\rangle_V=-\frac{T'}T\,\partial_\theta B.}
\tag{1}
\]
No invariant-phase ansatz for \(W\) was used.

**Period and circulation jets.** For the analytic core in the question, put \(s=r-1\), \(\rho=\sqrt{2\psi}\), \(c=\cos\alpha\), and write
\[
(s,z)=\rho e^h(\cos\alpha,\sin\alpha),\qquad
h=\rho g(\alpha)+\rho^2 k(\alpha)+O(\rho^3).
\]
The analytic ansatz gives \(g=A\cos\alpha+D\sin\alpha\). With \(R^2=s^2+z^2\), inversion gives \(\psi=R^2/2-(As+Dz)R^2+O(R^4)\). Thus the degree-one terms of \(\Delta_*\psi=(br^2-L)L'\) give
\[
-8(As+Dz)-s=-4s,
\]
so \(A=3/8\) and \(D=0\).

Write \(\langle\cdot\rangle\) for the \(\alpha\)-mean, \(d=\langle k\rangle\), and \(H=e^{2h}(1+\rho h_\rho)\). Multiplying the expansions for \(r\) and \(H\) gives
\[
\begin{aligned}
\langle rH\rangle &=1+P_2\rho^2+O(\rho^4),&
P_2&=4d+2A^2+2A,\\
\langle H/r\rangle &=1+N_2\rho^2+O(\rho^4),&
N_2&=4d+2A^2+\tfrac12-2A .
\end{aligned}
\]
The means have only even powers by diagonal projection. Hence \(P_2-N_2=1\). Since \(L=1-2\rho^2+O(\rho^4)\), the twist identity \(\tfrac12\langle rH\rangle-L\langle H/r\rangle=-\tfrac12\) gives \(P_2/2-N_2+2=0\). Thus \(P_2=6\) and \(d=159/128\). Closure takes two meridional turns, so \(T=4\pi\langle rH\rangle\) and \((T'/T)(0)=12\).

For the circulation jet, the core's expression for \(S\) gives
\[
S=\left\langle\frac{1+h_\alpha^2}{r(1+\rho h_\rho)}\right\rangle
=1+\left(\tfrac12+A^2-2d\right)\rho^2+O(\rho^4)
=1-\tfrac{59}{32}\rho^2+O(\rho^4).
\]
Since \(L=1-2\rho^2 S\), this gives \(\mu'(0)=L''(0)=59/2\).

**Ring smoothness and torque.** Write \(W=e^{2i\theta}(u,v,w)\) in the cylindrical orthonormal frame. This frame is smooth near \(r=1\), so Cartesian smoothness gives ordinary Taylor expansions in \((s,z)\). The ring angular speed is \(1/2\); hence \(VB=0\) forces \(B\) to vanish on the ring. Its linear amplitude is annihilated by \(-z\partial_s+s\partial_z+i\), so
\[
B=e^{2i\theta}\bigl(\beta(s-iz)+O(R^2)\bigr).
\]
Start an orbit at \(\theta=\alpha=0\). Uniformly over one period its meridional position is \(\rho(\cos t,\sin t)+O(\rho^2)\), by the linearized meridional flow, and \(\theta=t/2+O(\rho)\). Consequently, with \(u_0,w_0\) denoting ring values,
\[
\langle W\psi\rangle_V
=\frac{\rho}{4\pi}\int_0^{4\pi} e^{it}(u_0\cos t+w_0\sin t)\,dt+O(\rho^2)
=\tfrac{\rho}{2}(u_0+iw_0)+O(\rho^2).
\]
Substitution into (1), division by \(\rho\), and passage to the ring give
\[
u_0+iw_0=-\frac{96i}{59}\,\beta. \tag{2}
\]

Finally, the radial and vertical components of \(V\times Q=\nabla B\), evaluated on the ring where \(V_\theta=1/2\), give
\[
\partial_r(rv)=2iu_0+\mu(0)w_0+2\beta,\qquad
\partial_z(rv)=2iw_0-\mu(0)u_0-2i\beta.
\]
For the physical field \(\Re W\), the azimuthal mean of the quadratic axial torque density \((\Re W)\cdot\nabla(r\Re W_\theta)\) on the ring is therefore
\[
\tfrac12\Re\!\left[\bar u_0\,\partial_r(rv)+\bar w_0\,\partial_z(rv)\right]
=\Re\!\left[\overline{u_0+iw_0}\,\beta\right]=0
\]
by (2). The azimuthal derivative contributes zero because it averages a derivative of a periodic square. By incompressibility and the divergence theorem, integrating this density over the shrinking solid torus gives its angular-momentum flux, up to the orientation sign. Continuity gives the stated zero limit after division by volume. Since \(H_L=-4I\) meridionally and the tangential Hessian entry is zero, this cannot match \(-\nu\operatorname{tr}H_L+\gamma M/2\). The sign test thus fails already as a necessary condition, without having to establish local existence of a mode.
