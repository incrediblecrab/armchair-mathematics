REPORT:

Neither `answer_P` nor `answer_notP` is proved. The common pressure Hessian does cancel from the finite-circle distortion equation. The first coefficient that survives is \(p_{rrrr}(0,t)\), and there is a launch-time obstruction to controlling it: **smooth admissible data can converge to one fixed datum in both \(H^{9/2}\) and \(C^3\), with identical energy, affine velocity jet, and pressure Hessian at the origin, while the initial distortion curvature tends to either \(+\infty\) or \(-\infty\).** This is an instantaneous result, not a blowup or a reversal result.

### Relative motion and its first coefficient

Consider a smooth axisymmetric, equatorially symmetric classical branch. Write \(P_t(s)=p((s,0,0),t)\) on the signed equatorial line; \(P_t\) is even. For a circle launched at radius \(d>0\) in the affine plateau of angular speed \(c\), angular momentum conservation gives \(g=cd^2\). Its radius satisfies
\[
r_{tt}=\frac{c^2d^4}{r^3}-P_t'(r).
\]
At the origin the planar derivative of the flow is a rotation times a dilation \(L>0\). If \(J\) is the axial stretch, volume preservation gives \(L^2J=1\). Dividing the radial equation by \(d\) and taking \(d\downarrow0\) gives
\[
L_{tt}=\frac{c^2}{L^3}-P_t''(0)L.
\]
Indeed, the planar flow evaluated at \(d e_1\) is smooth and odd in signed \(d\), by rotation through \(\pi\). Dividing its planar coordinates by \(d\) gives smooth even functions with nonzero limiting vector. Thus \(r/d\), for positive \(d\), extends smoothly and evenly across zero, including after time differentiation on a smooth branch.

Set \(r=dLw\), \(\sigma_t=L^{-2}\), and \(\sigma(0)=0\). Direct differentiation gives \(r_t=d(L_tw+w_\sigma/L)\), hence \(r_{tt}=d(L_{tt}w+w_{\sigma\sigma}/L^3)\). Substituting both radial equations gives the exact cancellation
\[
\boxed{\quad
w_{\sigma\sigma}+c^2(w-w^{-3})
=-L^4w\left(\frac{P_t'(r)}r-P_t''(0)\right).
\quad}
\]
Since \(P_t'(0)=P_t'''(0)=0\), Taylor's theorem on \([0,r]\) gives a \(\xi\in(0,r)\) with
\[
\frac{P_t'(r)}r-P_t''(0)=\frac{r^2}{6}P_t^{(4)}(\xi).
\]
Also \(w-w^{-3}=(w-1)(w+1)(w^2+1)/w^3\). Consequently, for \(w=1+d^2B+O(d^4)\), division by \(d^2\) and passage to the limit give
\[
\boxed{\quad B_{\sigma\sigma}+4c^2B=-\tfrac16 L^6P_t^{(4)}(0),
\qquad B(0)=B_\sigma(0)=0.\quad}
\]
The zero data follow from \(r(0,d)=d\), \(r_t(0,d)=dL_t(0)\). The smooth even extension justifies differentiating the expansion in time here; a pointwise expansion in \(d\) alone would not justify that step.

There is also a finite-radius estimate. Denote the right-hand side of the exact equation by \(F\). Then
\[
Q=w_\sigma^2+c^2(w-w^{-1})^2,\qquad Q_\sigma=2w_\sigma F.
\]
Since \(|w_\sigma|\le\sqrt Q\), integration of the derivative of \(\sqrt{Q+\epsilon}\) and passage to \(\epsilon\downarrow0\) give \(\sqrt{Q(\sigma)}\le\int_0^\sigma |F|\,ds\) from affine launch. Thus the relevant missing bound is on forcing **along the evolution**, not just at launch.

### Separated Newtonian pressure

For velocity stress supported in \(|y|\ge D\), let \(p_{\rm ext}\) be its Newtonian pressure and \(E=\int |u|^2\). Along a unit direction \(e\), its kernel at unit displacement \(n\), contracted with a unit stress direction \(\hat u\), is \(1/(4\pi)\) times
\[
3(k+ah)^2(1+2bh+h^2)^{-5/2}-(1+2bh+h^2)^{-3/2},
\quad a=e\cdot\hat u,\quad b=e\cdot n,\quad k=\hat u\cdot n,
\]
when the displacement is varied to \(n+he\). The fourth derivative at \(h=0\) is a polynomial in \(a,b,k\) whose absolute coefficient sum is \(29520\). Each variable has absolute value at most one. Homogeneity therefore bounds the differentiated kernel by \(29520|u(y)|^2/(4\pi|x-y|^7)\). For \(r\le D/2\), this bound is integrable uniformly along the segment, since \(|x-y|\ge D/2\). Applying the preceding Taylor formula to an even exterior pressure gives
\[
\left|\frac{p_{{\rm ext},r}(r)}r-p_{{\rm ext},rr}(0)\right|
\le \frac{157440}{\pi}\frac{Er^2}{D^7}.
\]
In particular its contribution to \(|F|\) is at most \((157440/\pi)E d^2L^6|w|^3/D^7\).

The powers \(r^2D^{-7}\) are attained. Write \(s=|y|\), \(m=y_3/s\), and take a smooth azimuthal shell velocity
\[
u_\theta=A f(s/D)\sqrt{1-m^2}\sqrt{1+eC_4(m)},\qquad
C_4(m)=\frac{315m^4-210m^2+15}{8},
\]
with \(f\) supported in \((1,2)\) and \(|e|<1/15\). This is smooth even at the axis because \(\sqrt{1-m^2}\,e_\theta=(-y_2,y_1,0)/s\). It is divergence-free. At an axial observation point the azimuthal velocity is perpendicular to the displacement, so the contracted kernel is \(-|u|^2/(4\pi|ze_3-y|^3)\). With \(q=z/s\), exact angular integration gives
\[
\int_{-1}^1\frac{(1-m^2)(1+eC_4(m))}{(1-2qm+q^2)^{3/2}}\,dm
=\frac43+\frac{60}{11}e q^4\qquad(|q|<1).
\]
This follows by substituting \(v=\sqrt{1-2qm+q^2}\); equivalently it follows from Gegenbauer orthogonality with weight \(1-m^2\).

The regular axisymmetric harmonic with axial value \(z^4\) is
\[
H_4=z^4-3z^2r^2+\tfrac38r^4.
\]
There are no undetected harmonic terms: for an axisymmetric harmonic expansion \(\sum_j a_j(z)r^{2j}\), the Laplace equation gives \(4(j+1)^2a_{j+1}=-a_j''\), so the axial values determine the expansion. Writing \(I_k=\int_1^2 a^k f(a)^2\,da\), the nonconstant interior pressure is \(-30A^2 e I_{-5}H_4/(11D^4)\), and \(E=(8\pi/3)A^2D^3 I_2\). Thus the exact equatorial defect is
\[
-\frac{135}{88\pi}\frac{e E I_{-5}}{I_2}\frac{r^2}{D^7}.
\]

### Opposite launch curvatures at the same core Hessian

Start with the meridional streamfunction \(\psi=r^2z\chi/2\) and swirl \(u_\theta=r\chi\), where \(\chi\) is a smooth cutoff in \(s^2\), equal to one for \(s\le1\) and zero for \(s\ge2\). The components \(u_r=-\psi_z/r,\ u_z=\psi_r/r\) extend smoothly across the axis and satisfy \(\partial_r(ru_r)+r\partial_z u_z=0\). The core velocity is \(Ax\), where
\[
A=\begin{pmatrix}-1/2&-1&0\\1&-1/2&0\\0&0&1\end{pmatrix}.
\]
In particular \(c=1\) and \(\Delta p=-\operatorname{tr}(A^2)=1/2\) there.

First calibrate a **fixed** background. If its original jets are \(h_2=p_{zz}(0)\), \(h_4=p_{rrrr}(0)\), put an additional disjoint swirl shell in \(3<s<4\) with speed
\[
f(s)\sqrt{1-m^2}\sqrt{T+uC_2(m)+vC_4(m)},\qquad C_2=(15m^2-3)/2.
\]
Take \(f\) smooth, compactly supported and nonzero, and \(T>6|u|+15|v|\). The same angular integral maps \(1,C_2,C_4\) to \(4/3,24q^2/7,60q^4/11\), respectively. Thus, with \(I_j=\int f(s)^2s^{-j}\,ds\) in this calibration, the nonconstant interior pressure added is
\[
-\frac{12u I_3}{7}(z^2-r^2/2)-\frac{30v I_5}{11}H_4.
\]
Taking \(u=7(h_2+2)/(24 I_3)\), \(v=11h_4/(270 I_5)\) makes \(p_{zz}=-2,\ p_{rrrr}=0\) at the origin. The Laplacian fixes \(p_{rr}=5/4\). Hence this background has \(J'(0)=1,\ J''(0)=2,\ L'(0)=-1/2,\ L''(0)=-1/4\).

Now fix \(0\le g\le1\) smooth, nonzero, compactly supported in \((1,2)\), and put \(M=\int_1^2 a^{-3}g(a)\,da>0\). On each disjoint annulus \(\lambda<s<2\lambda\), \(\lambda=2^{-j}\), \(1\le j\le N\), multiply **only the swirl** by
\[
\sqrt{1+\eta\lambda^2g(s/\lambda)C_4(m)}.
\]
The kinetic energy on every sphere is unchanged, since \(\int_{-1}^1(1-m^2)C_4(m)\,dm=0\). The data remain smooth, compactly supported and divergence-free, hence admissible. They agree with \(Ax\) for \(s<2^{-N}\).

At an axial observation point, the mixed meridional–azimuthal stress contributes zero: the displacement has no azimuthal component, and the two velocity components are orthogonal. The changed axial kernel consequently sees only the change in squared swirl. For \(|z|<\lambda\), the radial density of this pressure change is
\[
-\frac{\eta\lambda^2}{2}\,s\,g(s/\lambda)\frac{60}{11}(z/s)^4\,ds
=-\frac{30\eta}{11}z^4 a^{-3}g(a)\,da,\qquad s=\lambda a.
\]
Every scale contributes the same quartic. Harmonic continuation in the unchanged interior ball gives the **exact** pressure difference
\[
\delta p=-\frac{30}{11}\eta NM H_4,\qquad
\delta\!\left(\frac{p_r}{r}-p_{rr}(0)\right)
=-\frac{45}{11}\eta NM r^2\quad(z=0,\ 0<r<2^{-N}).
\]
The Hessian has not changed. The calibrated background has zero equatorial fourth derivative, so the perturbed datum has \(p_{rrrr}(0)=-270\eta NM/11\) and
\[
B_{\sigma\sigma}(0)=\frac{45}{11}\eta NM.
\]
The same shell computation works without the meridional component: for a radially cut-off pure solid rotation the unperturbed interior pressure is \((2r^2+z^2)/5\) up to a constant. Calibration above shows that the obstruction persists even with initially accelerating axial stretch.

To check the strength of the perturbation, rationalize the square-root difference. On a shell it has velocity form \(\eta\lambda^3 F_{\lambda,\eta}(y/\lambda)\), with uniformly smooth profiles supported in a fixed annulus for small \(|\eta|\). The \(k\)-th velocity derivative therefore costs \(O(|\eta|\lambda^{3-k})\) pointwise. Disjoint supports give \(C^3\) cost \(O(|\eta|)\); the squared \(L^2\) cost for each \(k\le4\) is \(O(\eta^2\lambda^{9-2k})\) per shell. For the half-derivative of the fourth derivative, the squared Gagliardo seminorm has scale exponent \(2(3-4)+6-4=0\). At a pair \((x,y)\), at most two shell differences are nonzero, so the squared seminorm of the sum is at most twice the sum of the squared seminorms. The total \(H^{9/2}\) perturbation is therefore \(O(\sqrt N|\eta|)\).

Taking \(\eta=\pm\epsilon N^{-3/4}\) for fixed small \(\epsilon>0\) gives the claimed convergence, while \(B_{\sigma\sigma}(0)=\pm(45M\epsilon/11)N^{1/4}\). The affine **jet** is fixed, not the radius of the affine plateau.

**What failed.** The separated-stress estimate controls only the exterior term. The shell construction rules out a locally bounded estimate for the *instantaneous normalized curvature* from the stated energy, core jet, Hessian, \(C^3\), and \(H^{9/2}\) controls alone. It does not show that the large curvature persists for any uniform time, that a fixed positive-radius circle loses coherence, or that \(J\) keeps increasing. The cancellation is useful for identifying the missing near-field estimate; it does not close either direction of the global problem.

### Lean record

The exact proof texts that compiled are the supplied turn **1**, **2**, and **4** Lean blocks, unchanged, inside `Problem`. Turn 3 did not compile; turn 4 is its successful replacement. For clarity, the distinction between those formal results and the analytic computations above is:

| Compiled Lean text in `namespace CircleDistortion` | What it proves |
|---|---|
| Turn 1: `radius_velocity`, `radius_acceleration`, `relative_equation`, `scaled_relative_equation` | The time change and exact cancellation from the two scalar radial acceleration hypotheses, followed by the finite-\(d\) factorization. |
| Turn 2: `rolle_prefix` (private), `pressure_defect_sample`, `pressure_defect_bound` | The exact fourth-derivative sample and its \(r^2M/6\) bound from the derivative chain and parity jets. |
| Turn 4: `acceleration_coefficient_limit`, `affine_launch`, `distortion_energy_rate` | Convergence of the normalized acceleration to \(-L^6p_4(0)/6-4c^2B\) given convergence of the normalized displacement; the affine initial values; and the exact energy derivative \(2w_\sigma F\). |

These Lean lemmas do not construct the symmetric Euler flow or prove the Newtonian representation from `EulerGlobalSol`. The shell constants and harmonic polynomials were checked by exact symbolic computation in turns 5–7; the smooth-data construction and its norm estimates are analytic arguments, not Lean proofs of either target.
