REPORT:

Neither `answer_P` nor `answer_notP` is proved. The angular integral \(Q\) gives a **conditional continuation criterion**: a finite maximal time \(T\) for a smooth strong solution requires \(\int_0^T Q(t)\,dt=\infty\). The missing estimate cannot follow from the scalar energy and enstrophy balances alone. An explicit family satisfies both balances exactly while its angular integral diverges logarithmically. That family is **not** a Navier–Stokes solution.

**Angular estimate.** Write \(a=|\omega|\), \(n=\omega/a\) off the zeros, \(n=0\) at the zeros, and \(N=a\,n\otimes n\). For two nonzero vorticities with magnitudes \(a,b\) and directions \(n,m\), contraction of the rank-one matrices gives
\[
|N_x-N_y|_F^2-(a-b)^2
=2ab\bigl(1-(n\cdot m)^2\bigr)=2ab|n\times m|^2.
\]
If either vorticity vanishes, both sides vanish. In particular, antiparallel pairs contribute zero, even when their magnitudes differ.

There is an unconditional spatial bound on \(Q\). Put \(q(u,v)=|u\times v|^2/(|u||v|)\), zero at a zero denominator. For \(p=|u||v|>0\) and \(d=u\cdot v\), Lagrange’s identity gives
\[
q(u,v)+(|u|-|v|)^2+\frac{(p-d)^2}{p}=|u-v|^2.
\]
Consequently \(0\le q(u,v)\le\min(|u-v|^2,|u||v|)\), including at zeros. Set \(Z=\|\omega\|_2^2\), \(D=\|\nabla\omega\|_2^2\). For a displacement \(re\), \(|e|=1\), integration along the segment and Cauchy–Schwarz give
\[
\int|\omega(x+re)-\omega(x)|^2\,dx\le r^2\|\partial_e\omega\|_2^2.
\]
Use this bound for \(r<R\), and \(\int a(x)a(x+re)\,dx\le Z\) for \(r\ge R\). Since \(\int_{S^2}e_i e_j\,de=(4\pi/3)\delta_{ij}\), radial integration against \(r^{-4}\,d^3(re)\) gives
\[
Q\le 4\pi\left(\frac{DR}{3}+\frac ZR\right).
\]
Taking \(R=\sqrt{3Z/D}\) yields \(Q\le 8\pi\sqrt{ZD/3}\); the zero cases follow by taking limits in the preceding inequality. This proves spatial finiteness for \(H^1\) vorticity, not time integrability up to a singular time.

**Stretching and continuation.** Let \(S=\int\omega\cdot(\omega\cdot\nabla)u\). For smooth decaying solenoidal fields, differentiating Biot–Savart gives the stretching kernel with angular factor \((e\cdot n_x)(e\cdot(n_x\times n_y))\), where \(e=(x-y)/|x-y|\). The term differentiating the numerator contracts to zero. Write \(s=|n_x\times n_y|\). When \(s>0\), \(c=(n_x\times n_y)/s\) and \(n_x\) are orthonormal, so
\[
2|(e\cdot n_x)(e\cdot c)|\le (e\cdot n_x)^2+(e\cdot c)^2\le1.
\]
When \(s=0\) the angular factor vanishes. Thus, writing \(r=|x-y|\),
\[
|S|\le \frac{3}{8\pi}\iint \frac{a_x^2a_y s}{r^3}\,dx\,dy.
\]
Split the integrand as \((\sqrt{a_xa_y}\,s/r^2)(a_x\sqrt{a_xa_y}/r)\). The squared integrals of these factors are \(Q\) and \(J=\int a^3 I_1a\), respectively, with \(I_1a(x)=\int a(y)/|x-y|^2\,dy\). Hardy–Littlewood–Sobolev, interpolation, and Sobolev give
\[
J\le \|a\|_{18/5}^3\|I_1a\|_6
 \le C\|a\|_2^2\|a\|_6^2
 \le C ZD,
\]
using \(|\nabla a|\le|\nabla\omega|\). These estimates also justify absolute integration of the contracted kernel. Cauchy–Schwarz therefore yields \(S^2\le K^2QZD\) for a universal \(K\).

For a strong solution let \(H=\|f\|_2^2\). Integration by parts bounds the enstrophy forcing term by \(\|f\|_2\|\operatorname{curl}\omega\|_2=\sqrt{HD}\), since \(\operatorname{div}\omega=0\). Applying Young’s inequality separately to stretching and forcing gives
\[
Z'+\nu D\le \frac{2}{\nu}(K^2QZ+H).
\]
With \(U(t)=Z(t)+\nu\int_0^t D\), one has \(U'\le (2K^2/\nu)QU+2H/\nu\). Multiplication by the integrating factor gives
\[
U(t)\le
\left(Z(0)+\frac2\nu\int_0^t H\right)
\exp\!\left(\frac{2K^2}{\nu}\int_0^t Q\right).
\]
Admissible force has integrable \(H\) by the force-slice estimate. On a finite interval, bounded \(Z\) gives bounded \(\|u\|_6\) by solenoidality and Sobolev, hence Serrin continuation. This is an analytic implication for the strong solution, not a Lean construction of that solution.

**Why the two balances do not close the estimate.** Let \(g=e^{-(x^2+y^2+z^2)/2}\) and take the solenoidal profile
\[
u=g\bigl(x(1-z^2),\,y(1-z^2),\,z(x^2+y^2-2)\bigr),\qquad
\omega=gz(x^2+y^2+z^2-7)(-y,x,0).
\]
The exact Gaussian moment computation in turn 5 gives, with \(E_0=\|u\|_2^2\),
\[
(E_0,Z_0,D_0)=\pi^{3/2}(7/4,63/8,693/16),\qquad
S_0=(32/27)(2\pi/3)^{3/2}.
\]
It uses vanishing odd moments and normalized even moments \((2m-1)!!/k^m\) for weight \(e^{-kx^2/2}\). Also \(0<Q_0<\infty\): finiteness follows from the spatial bound, and the vorticities at \((1,0,1)\) and \((0,1,1)\) are nonzero and perpendicular, giving positivity on a product of neighborhoods.

Set
\[
A=\nu(D_0+Z_0^2/E_0)/S_0,\qquad
\lambda=(1-18\nu t)^{-1/2},\qquad u_*(x,t)=A\lambda u(\lambda x).
\]
Changing spatial variables gives
\[
(E,Z,D,S,Q)=
(A^2E_0/\lambda,\ A^2\lambda Z_0,\ A^2\lambda^3D_0,\
 A^3\lambda^3S_0,\ A^2\lambda^2Q_0).
\]
Since \(\lambda'=9\nu\lambda^3=(2\nu Z_0/E_0)\lambda^3\), differentiation gives **both** \(E'=-2\nu Z\) and \(Z'=2S-2\nu D\). Nevertheless,
\[
\int_0^t Q(s)\,ds=\frac{A^2Q_0}{18\nu}\log\frac1{1-18\nu t}.
\]
The failure of the PDE can also be located exactly. At \(\lambda x=(1,0,1)\), the second component of \(\partial_t\omega_*+(u_*\cdot\nabla)\omega_*-(\omega_*\cdot\nabla)u_*-\nu\Delta\omega_*\), divided by \(A\lambda^4\), is
\[
-85\nu e^{-1}-2Ae^{-2}\ne0.
\]
Thus pressure cannot repair the defect, and an admissible force cannot supply it: its curl is bounded, whereas the required curl grows like \(\lambda^4\). The example rules out an inference from the balances, **not** regularity for these initial data.

**Lean status.** No combined Lean run compiled cleanly. Every run encountered the prepended library error in `force_slice_L2_bound`: `eLpNorm_mono_ae hmajor` expected a measurability argument before `hmajor`. At declaration level, the exact proof texts that received no errors were `vort_tensor_identity` in turn 1, the full factorization and integral Cauchy–Schwarz block in turn 2, `absorb_enstrophy` in turn 3, `rescaled_balance_pair` in turn 4, and the corrected `primitive_gronwall`, `kernel_direction_factor`, and `scale_angular_primitive` in turn 6. For example, the tensor proof was:

```lean
open scoped BigOperators

private abbrev VortSpace := EuclideanSpace ℝ (Fin 3)

def vortCrossSq (n m : VortSpace) : ℝ :=
  (n 1 * m 2 - n 2 * m 1)^2 +
  (n 2 * m 0 - n 0 * m 2)^2 +
  (n 0 * m 1 - n 1 * m 0)^2

theorem vort_tensor_identity (a b : ℝ) (n m : VortSpace)
    (hn : a * (∑ i, n i ^ 2) = a) (hm : b * (∑ i, m i ^ 2) = b) :
    (∑ i, ∑ j, (a * n i * n j - b * m i * m j)^2) - (a - b)^2 =
      2 * a * b * vortCrossSq n m := by
  calc
    _ = (a * (∑ i, n i ^ 2) - b * (∑ i, m i ^ 2))^2 +
          2 * a * b * vortCrossSq n m - (a - b)^2 := by
      simp [Fin.sum_univ_succ, vortCrossSq] <;> ring
    _ = _ := by rw [hn, hm]; ring
```

Turn 7 did not certify the increment-defect chain: `ring` in `lagrange_three` left coordinate indices written with `Fin.succ` unmatched against numeral indices. The spatial bound above is analytic. The line remains useful as a continuation criterion, but deciding `P` by it requires a dynamical bound on \(\int Q\,dt\) that distinguishes actual vorticity evolution from the explicit balance-preserving family.
