REPORT:

Neither `answer_P` nor `answer_notP` is proved. The material-circle argument does give a Lean-verified obstruction: **a torque-free material trajectory of an `EulerGlobalSol` cannot approach the origin along times converging to a finite time unless its initial axial angular momentum is zero.** Thus the proposed crossings would suffice; no control of distant vorticity maxima is needed. The missing step is dynamical: I did not establish even the first halving for the proposed datum, let alone all halvings in finite total time.

**What the crossings would imply.** Write \(r(t)\) for the material circle’s radius, \(u=r'\), and \(g=rU^\theta\). The proposed datum is smooth across the axis: writing \(R=\sqrt{r^2+z^2}\) and \(f(R)=\chi(R^2)\), the apparent quotient \(f'(R)/R\) in its Cartesian components is \(2\chi'(R^2)\). The streamfunction gives zero divergence off the axis, hence everywhere by continuity. Compact support gives the required decay of every derivative. On the classical branch, uniqueness preserves rotations about the axis and reflection in \(z=0\). The circle therefore stays in that plane, and the axisymmetric pressure has zero axial torque. Consequently \(g=b r_0^2>0\) is constant.

In particular, at radius \(r_j=2^{-j}r_0\) the tangential speed is \(2^j b r_0\). The positions converge to the origin regardless of their azimuths. If the crossing times converge to \(T<\infty\), joint continuity of velocity at \((0,T)\) already gives a contradiction for any agreeing global solution. There is also the stated vorticity bound: integrating \(\partial_r(rU^\theta)=r\omega^z\) from the axis gives
\[
 |g|\le \tfrac12 r_j^2\max_{0\le s\le r_j}|\omega^z(s,0,\tau_j)|.
\]
For successive first crossings, integration of \(-(\log r)'=-u/r\) gives \((\tau_{j+1}-\tau_j)h_j=\log 2\), without monotonicity between crossings. Thus it really is enough to prove \(\sum_j 1/h_j<\infty\) on one classical branch, using the compact-vorticity uniqueness result in the question to compare with any proposed global solution.

**The initial pressure does not give a cutoff-independent compression estimate.** For the classical branch take the Newtonian pressure, determined up to a spatial constant. Put \(D=\int_0^\infty f'(R)^2\,dR/R\). The exact result on the plateau containing the circle is
\[
 \frac{p_r(r,0,0)}r
 =-\frac{12}{7}a^2+\frac45 b^2+\frac87a^2 D r^2 .
\]
Here is how the exterior cutoff enters. In spherical coordinates with \(c=z/R\), the radial, polar and azimuthal velocities are
\[
 aR(3c^2-1)f,\qquad
 -aRc\sqrt{1-c^2}(3f+Rf'),\qquad bR\sqrt{1-c^2}f .
\]
Expanding \(S=\operatorname{div}((U\cdot\nabla)U)=-\Delta p\) in Legendre polynomials gives only degrees \(0,2,4\). On the plateau \(S_0=6a^2-2b^2\) and \(S_2=S_4=0\). The exact symbolic calculation for the other two coefficients gives
\[
\begin{aligned}
 S_2/R &=
 \left[a^2\left(-\tfrac{2}{21}R^2 f'^2+\tfrac47 Rff'+\tfrac{10}{7}f^2\right)
              +\tfrac23 b^2 f^2\right]',\\
 S_4/R^3 &=
 a^2\left[\tfrac8{35}f'^2-\tfrac{48}{35}ff'/R\right]'
             +\tfrac{48}{7}a^2 f'^2/R .
\end{aligned}
\]
For \(\ell=2,4\), the regular interior pressure coefficient multiplying \(R^\ell P_\ell(c)\) is \((2\ell+1)^{-1}\int_0^\infty S_\ell(s)s^{1-\ell}\,ds\), by the radial Poisson equation with decay at infinity. The two integrals are respectively \(-10a^2/7-2b^2/3\) and \(48a^2D/7\), since \(f=1\) near zero and vanishes near infinity. Adding the degree-zero pressure \(-S_0R^2/6+\mathrm{const}\), setting \(c=0\), and differentiating gives the displayed \(p_r/r\).

The radial equation is \(r''=g^2/r^3-p_r\). Thus the *instantaneous* compression \(H=-r'/r\), as distinct from the stage average \(h_j\), satisfies
\[
 H(0)=a,\qquad H'(0)=-\tfrac57a^2-\tfrac15 b^2+\tfrac87 a^2D r_0^2.
\]
Both signs of \(H'(0)\) are attainable with the same \(a,b,r_0\) and the same velocity near the circle. Dilating the cutoff by \(L\) multiplies \(D\) by \(L^{-2}\). Conversely, making its drop from one to zero occur in \([R_1,R_1+\epsilon]\), \(R_1>r_0\), gives \(1\le D\int_{R_1}^{R_1+\epsilon}R\,dR\) by Cauchy–Schwarz. This makes \(D\) arbitrarily large. Positive \(H'(0)\) can therefore be arranged, but it does not bound even one \(h_j\) from below over a full halving.

**A necessary pressure estimate for repeated crossings.** Put \(F(t)=p_r(r(t),0,t)\) and \(G=|g|\). Differentiating \(-ru-2G\log r\) using \(u'=G^2/r^3-F\) gives \(rF-(u+G/r)^2\). At a first inward crossing \(u(\tau_j)\le0\), so integration yields the Lean-verified bound
\[
 \int_0^{\tau_j}rF\,dt\ \ge\ r_0u(0)+2Gj\log 2.
\]
There is a stronger necessary bound on the **absolute** pressure impulse. For \(W=\sqrt{u^2+G^2/r^2}>0\), differentiation gives \(WW'=u(u'-G^2/r^3)=-uF\). Since \(|u|\le W\), integration gives
\[
 \int_0^{\tau_j}|F|\,dt\ \ge\ W(\tau_j)-W(0)
 \ \ge\ 2^jG/r_0-W(0).
\]
This last estimate is analytic only: Turn 9 did not compile because the derivative calculation left a pointwise function quotient unapplied in the ring normalization. Neither estimate forces the pressure to deliver the required impulse. The line remains a localized conditional blowup test, not a construction of blowup.

**Compiling Lean text.** The following are the successful Turn 4 and Turn 8 declarations, in the supplied `Problem` context. The scalar lemmas assume the radial ODE; the material-trajectory lemmas use `EulerGlobalSol` itself and explicitly assume zero torque where needed.

```lean
namespace CircleCascade

theorem compression_integral {r u : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ t ∈ uIcc a b, 0 < r t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt r (u t) t)
    (hc : ContinuousOn u (uIcc a b)) :
    (∫ t in a..b, -(u t / r t)) = Real.log (r a / r b) := by
  have cr : ContinuousOn r (uIcc a b) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun t => -Real.log (r t)) (f' := fun t => -(u t / r t))
    (fun t ht => ((hu t ht).log (hr t ht).ne').neg)
    (hc.div cr (fun t ht => (hr t ht).ne')).neg.intervalIntegrable
  rw [Real.log_div (hr a left_mem_uIcc).ne' (hr b right_mem_uIcc).ne']
  linarith only [he]

theorem pressure_work_derivative
    {r u F : ℝ → ℝ} {G t : ℝ} (hr : 0 < r t)
    (hu : HasDerivAt r (u t) t)
    (ha : HasDerivAt u (G ^ 2 / r t ^ 3 - F t) t) :
    HasDerivAt (fun s => -(r s * u s) - 2 * G * Real.log (r s))
      (r t * F t - (u t + G / r t) ^ 2) t := by
  convert (hu.mul ha).neg.sub ((hu.log hr.ne').const_mul (2 * G)) using 1 <;>
    field_simp [hr.ne'] <;> ring

theorem pressure_work_identity {r u F : ℝ → ℝ} {a b G : ℝ}
    (hr : ∀ t ∈ uIcc a b, 0 < r t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt r (u t) t)
    (ha : ∀ t ∈ uIcc a b, HasDerivAt u (G ^ 2 / r t ^ 3 - F t) t)
    (hF : ContinuousOn F (uIcc a b)) :
    (∫ t in a..b, r t * F t) =
      r a * u a - r b * u b + 2 * G * Real.log (r a / r b) +
        (∫ t in a..b, (u t + G / r t) ^ 2) := by
  have cr : ContinuousOn r (uIcc a b) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have cu : ContinuousOn u (uIcc a b) :=
    fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have cp : ContinuousOn (fun t => r t * F t) (uIcc a b) := cr.mul hF
  have cs : ContinuousOn (fun t => (u t + G / r t) ^ 2) (uIcc a b) :=
    (cu.add (continuousOn_const.div cr (fun t ht => (hr t ht).ne'))).pow 2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun t => -(r t * u t) - 2 * G * Real.log (r t))
    (f' := fun t => r t * F t - (u t + G / r t) ^ 2)
    (fun t ht => pressure_work_derivative (hr t ht) (hu t ht) (ha t ht))
    (cp.sub cs).intervalIntegrable
  rw [intervalIntegral.integral_sub cp.intervalIntegrable cs.intervalIntegrable] at he
  rw [Real.log_div (hr a left_mem_uIcc).ne' (hr b right_mem_uIcc).ne']
  linear_combination he

theorem crossing_pressure_lower_bound {r u F : ℝ → ℝ} {a b G : ℝ} (hab : a ≤ b)
    (hr : ∀ t ∈ uIcc a b, 0 < r t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt r (u t) t)
    (ha : ∀ t ∈ uIcc a b, HasDerivAt u (G ^ 2 / r t ^ 3 - F t) t)
    (hF : ContinuousOn F (uIcc a b)) (hub : u b ≤ 0) :
    r a * u a + 2 * G * Real.log (r a / r b) ≤ ∫ t in a..b, r t * F t := by
  rw [pressure_work_identity hr hu ha hF]
  have hs : 0 ≤ ∫ t in a..b, (u t + G / r t) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  linarith only [hs, mul_nonpos_of_nonneg_of_nonpos (hr b right_mem_uIcc).le hub]

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem material_acceleration
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {t : ℝ} (ht : 0 < t)
    (hx : HasDerivAt x (v (x t) t) t) :
    HasDerivAt (fun s => v (x s) s) (-gradient (p · t) (x t)) t := by
  let V : X × ℝ → X := fun y => v y.1 y.2
  have hn : univ ×ˢ Ici (0 : ℝ) ∈ nhds (x t, t) :=
    prod_mem_nhds (by simp) (Ici_mem_nhds ht)
  have hd : DifferentiableAt ℝ V (x t, t) :=
    (hs.v_smooth.differentiableOn (by simp) _ (mem_of_mem_nhds hn)).differentiableAt hn
  let D := fderiv ℝ V (x t, t)
  have chain (k : ℝ → X × ℝ) (w : X × ℝ) (hk : k t = (x t, t))
      (hw : HasDerivAt k w t) : HasDerivAt (V ∘ k) (D w) t := by
    have hdk : HasFDerivAt V D (k t) := by rw [hk]; exact hd.hasFDerivAt
    exact hdk.comp_hasDerivAt t hw
  have hpath : HasDerivAt (fun s => v (x s) s) (D (v (x t) t, 1)) t :=
    chain (fun s => (x s, s)) _ rfl (hx.prodMk (hasDerivAt_id t))
  have htime : HasDerivAt (v (x t) ·) (D (0, 1)) t :=
    chain (fun s => (x t, s)) _ rfl ((hasDerivAt_const t (x t)).prodMk (hasDerivAt_id t))
  have hspaceMap : HasFDerivAt (fun y : X => (y, t))
      ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) (x t) :=
    (hasFDerivAt_id (x t)).prodMk (hasFDerivAt_const t (x t))
  have hspace := (hd.hasFDerivAt.comp (x t) hspaceMap).fderiv
  have hpart : fderiv ℝ (v · t) (x t) (v (x t) t) = D (v (x t) t, 0) :=
    DFunLike.congr_fun hspace (v (x t) t)
  have he := hs.equation (x t) t ht.le
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), htime.deriv, hpart] at he
  have hsplit : D (v (x t) t, 1) = D (0, 1) + D (v (x t) t, 0) := by
    rw [← map_add]
    simp
  rwa [hsplit, he] at hpath

def axial (y w : X) : ℝ := y 0 * w 1 - y 1 * w 0

theorem material_angular_momentum
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {t : ℝ} (ht : 0 < t)
    (hx : HasDerivAt x (v (x t) t) t) :
    HasDerivAt (fun s => axial (x s) (v (x s) s))
      (axial (x t) (-gradient (p · t) (x t))) t := by
  have coord {q : ℝ → X} {d : X} (hq : HasDerivAt q d t) (i : Fin 3) :
      HasDerivAt (fun s => q s i) (d i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hq
  have hw := material_acceleration hs ht hx
  convert ((coord hx 0).mul (coord hw 1)).sub ((coord hx 1).mul (coord hw 0)) using 1
  all_goals first | rfl | (dsimp [axial]; ring)

theorem torque_free_endpoint
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {T : ℝ} (hT : 0 < T)
    (cx : ContinuousOn x (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (v (x t) t) t)
    (hp : ∀ t ∈ Ioo 0 T, axial (x t) (-gradient (p · t) (x t)) = 0) :
    axial (x T) (v (x T) T) = axial (x 0) (u₀ (x 0)) := by
  let L := fun t => axial (x t) (v (x t) t)
  let k := fun s : ℝ => (x s, s)
  have ck : ContinuousOn k (Icc 0 T) := cx.prodMk continuousOn_id
  have mk : MapsTo k (Icc 0 T) (univ ×ˢ Ici 0) := fun s hs' => ⟨mem_univ _, hs'.1⟩
  have cv : ContinuousOn (fun s => v (x s) s) (Icc 0 T) := hs.v_smooth.continuousOn.comp ck mk
  have cc {q : ℝ → X} (cq : ContinuousOn q (Icc 0 T)) (i : Fin 3) :
      ContinuousOn (fun s => q s i) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn cq
  have cL : ContinuousOn L (Icc 0 T) :=
    ((cc cx 0).mul (cc cv 1)).sub ((cc cx 1).mul (cc cv 0))
  have dL (s : ℝ) (hs' : s ∈ Ioo 0 T) : HasDerivAt L 0 s := by
    rw [← hp s hs']
    exact material_angular_momentum hs hs'.1 (hx s hs')
  obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope L hT cL
    (fun s hs' => (dL s hs').differentiableAt.differentiableWithinAt)
  rw [(dL c hc).deriv] at h
  have he : L T = L 0 := by
    have he' := (eq_div_iff (sub_ne_zero.mpr hT.ne')).mp h
    linarith
  simpa only [L, hs.init] using he

theorem no_finite_cascade
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {τ : ℕ → ℝ} {T : ℝ}
    (ht : ∀ n, 0 < τ n) (hT : 0 ≤ T)
    (hτ : Filter.Tendsto τ Filter.atTop (nhds T))
    (hy : Filter.Tendsto (fun n => x (τ n)) Filter.atTop (nhds 0))
    (cx : ∀ n, ContinuousOn x (Icc 0 (τ n)))
    (hx : ∀ n t, t ∈ Ioo 0 (τ n) → HasDerivAt x (v (x t) t) t)
    (hp : ∀ n t, t ∈ Ioo 0 (τ n) → axial (x t) (-gradient (p · t) (x t)) = 0) :
    axial (x 0) (u₀ (x 0)) = 0 := by
  have hm : Filter.Tendsto (fun n => (x (τ n), τ n)) Filter.atTop
      (nhdsWithin (0, T) (univ ×ˢ Ici 0)) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨hy.prodMk_nhds hτ,
      Filter.Eventually.of_forall (fun n => ⟨mem_univ _, (ht n).le⟩)⟩
  have hc : ContinuousWithinAt (↿v) (univ ×ˢ Ici 0) (0, T) :=
    hs.v_smooth.continuousOn _ ⟨mem_univ _, hT⟩
  have hv : Filter.Tendsto (fun n => v (x (τ n)) (τ n)) Filter.atTop (nhds (v 0 T)) :=
    hc.tendsto.comp hm
  have coord {q : ℕ → X} {w : X} (hq : Filter.Tendsto q Filter.atTop (nhds w)) (i : Fin 3) :
      Filter.Tendsto (fun n => q n i) Filter.atTop (nhds (w i)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hq
  have hL : Filter.Tendsto (fun n => axial (x (τ n)) (v (x (τ n)) (τ n))) Filter.atTop
      (nhds (axial 0 (v 0 T))) :=
    ((coord hy 0).mul (coord hv 1)).sub ((coord hy 1).mul (coord hv 0))
  have hG (n : ℕ) := torque_free_endpoint hs (ht n) (cx n) (hx n) (hp n)
  have hconst : Filter.Tendsto (fun n => axial (x (τ n)) (v (x (τ n)) (τ n))) Filter.atTop
      (nhds (axial (x 0) (u₀ (x 0)))) := by
    simp_rw [hG]
    exact tendsto_const_nhds
  simpa [axial] using tendsto_nhds_unique hconst hL

end CircleCascade
```
