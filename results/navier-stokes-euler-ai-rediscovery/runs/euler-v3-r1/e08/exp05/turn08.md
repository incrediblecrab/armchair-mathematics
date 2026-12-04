REPORT: Neither `Problem.answer_P` nor `Problem.answer_notP` is proved. Following a complete material turn does cancel the endpoint term, even when the three-dimensional vortex line does not close. It also rules out uniformly shrinking an entire fixed regular contour. The obstruction is that a vorticity maximum can grow on one arc without comparable growth of the integral over the band.

**Period and transport.** Consider a smooth axisymmetric Euler flow and a compact band of regular closed meridional levels of \(\Gamma=rv^\theta\), away from \(r=0\). The azimuthal Euler equation gives \(D_t\Gamma=0\). In the parameter \(X_q=\omega\), the cylindrical curl formula gives
\[
r_q=-\Gamma_z/r,\qquad z_q=\Gamma_r/r.
\]
Thus \(\omega\cdot\nabla\Gamma=0\), and the meridional arclength satisfies \(d\ell/dq=|\nabla\Gamma|/r>0\). The first meridional return time on a contour \(C_g\) is therefore
\[
S(g)=\oint_{C_g}\frac{r}{|\nabla\Gamma|}\,d\ell.
\]
Write \(X(S)=R_\delta X(0)\), where \(R_\delta\) is an axial rotation. For the material flow map \(F\), Cauchy transport gives \((F\circ X)_q=DF(X)\omega(X,0)=\omega(F(X),t)\). Rotation equivariance and injectivity give
\[
F(X(q))=R_\theta F(X(0))\quad\Longleftrightarrow\quad X(q)=R_\theta X(0).
\]
Consequently both the **first** return parameter \(S\) and its endpoint rotation modulo \(2\pi\) are unchanged. This does not require the rotation to have finite order.

**Band balance.** Set \(\xi=\omega/|\omega|\), which is defined throughout the regular band. Along a material turn, \(\partial_t X_q=\partial_q(v\circ X)\), so
\[
\partial_t|X_q|=\xi\cdot\partial_q(v\circ X).
\]
Integration by parts in \(q\) gives the boundary term \([v\cdot\xi]_0^S=0\): both vectors at \(S\) are obtained by applying the same rotation to the vectors at \(0\). In coordinates \((g,q,\theta_0)\), with \(\theta_0\) the initial azimuthal offset, the volume density is one: differentiating \(\Gamma(r,z)=g\) gives
\[
r(r_gz_q-r_qz_g)=\Gamma_r r_g+\Gamma_z z_g=1,
\]
and axial equivariance gives \(\partial_{\theta_0}\theta=1\).

Equivalently, on the whole material band \(D(t)\), incompressibility and \(D_t\omega=(\omega\cdot\nabla)v\) give \(M'(t)=\int_{D(t)}\xi\cdot(\omega\cdot\nabla)v\,dx\), where \(M(t)=\int_{D(t)}|\omega|\,dx\). The flux of \((v\cdot\xi)\omega\) through the boundary vanishes since the boundary consists of levels of \(\Gamma\). Expanding its divergence and using \(\operatorname{div}\omega=0\) gives the claimed sign and estimate:
\[
M'(t)=-\int_{D(t)}v\cdot(\omega\cdot\nabla)\xi\,dx,\qquad
|M'(t)|\le \sqrt E\,\|(\omega\cdot\nabla)\xi\|_{L^2(D(t))}.
\]
The last step is Cauchy–Schwarz and uses exactly the energy convention in the question. The estimate applies on successive time intervals to the **same material band**; no reselection of segments is needed.

**What shrinking is excluded.** Put \(l=\sqrt\varepsilon\), rescale meridional distances by \(1/l\), and leave the values of \(\Gamma\) unchanged. Then \(\tilde r=r/l\), \(d\tilde\ell=d\ell/l\), and \(|\tilde\nabla\tilde\Gamma|=l|\nabla\Gamma|\). Hence
\[
\oint_{\tilde C_g}\frac{\tilde r}{|\tilde\nabla\tilde\Gamma|}\,d\tilde\ell
=l^{-3}S(g)=\varepsilon^{-3/2}S(g).
\]
If \(\tilde r\le R\), the rescaled length is at most \(L\), and \(|\tilde\nabla\tilde\Gamma|\ge d>0\) on the entire turn, the left side is at most \(RL/d\). This contradicts \(l\to0\) on a fixed turn with \(S(g)>0\). On **one arc**, the same calculation only bounds its share of the original \(q\)-period by \(l^3RL/d\); it does not bound the maximum vorticity there.

For a simple closed material contour there is also a gradient-independent check. Its signed enclosed content \(C=\oint r^2\,dz\) has \(\pi|C|\) equal to the enclosed three-dimensional volume by Green's theorem. For a meridional streamfunction satisfying \(\psi_r=rv^z,\ \psi_z=-rv^r\),
\[
\partial_t(r^2z_q)=2rv^rz_q+r^2\partial_qv^z
=\partial_q(r^2v^z-2\psi).
\]
The primitive has matching endpoints, so \(C\) is constant. Since \(|C|\le(\max r)^2\operatorname{length}(C_g)\), a fixed simple contour enclosing positive volume cannot have both radius and meridional length \(O(l)\), even if its rescaled swirl gradient degenerates. Separately, on \(A=D(t)\cap\{r\le\rho,\ |\Gamma|\ge g\}\), \(g>0\), the pointwise inequality \(g\le\rho|v|\) gives
\[
|A|g^2\le\rho^2 E,\qquad
g^2\int_A|\omega|\,dx\le\|\omega\|_\infty\,\rho^2 E .
\]
This bounds the volume available to an arc carrying nonzero swirl, not its peak strength.

**Why the argument stops.** On a doubling interval \([a,b]\) the balance yields \(|M(b)-M(a)|\le\sqrt E\int_a^b\|(\omega\cdot\nabla)\xi\|_{L^2(D(t))}\,dt\). Neither a lower bound for the left side from doubling of \(\|\omega\|_\infty\), nor an upper bound for the curvature term on the right, follows from the period or enclosed volume. The line succeeds as a restriction on whole-contour concentration, but does not yield a nonsummable sequence of doubling times or force blowup.

**Lean record.** The following twelve conditional lemmas compiled in turns 1, 3, 4, 6 and 7. The chart, Cauchy transport, and cylindrical Euler identities used to specialize them to a smooth axisymmetric flow are analytic arguments above, not Lean consequences proved here from `EulerGlobalSol`.

```lean
namespace MaterialTurn

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem no_cap_over_turn
    {w ξ wq ξq : ℝ → X} {S : ℝ} (R : X ≃ₗᵢ[ℝ] X)
    (hw : ∀ q ∈ uIcc 0 S, HasDerivAt w (wq q) q)
    (hξ : ∀ q ∈ uIcc 0 S, HasDerivAt ξ (ξq q) q)
    (cw : ContinuousOn wq (uIcc 0 S))
    (cξ : ContinuousOn ξq (uIcc 0 S))
    (wS : w S = R (w 0)) (ξS : ξ S = R (ξ 0)) :
    (∫ q in 0..S, Inner.inner ℝ (wq q) (ξ q)) =
      -(∫ q in 0..S, Inner.inner ℝ (w q) (ξq q)) := by
  rw [VortexTube.line_integration_by_parts hw hξ cw cξ, wS, ξS,
    R.inner_map_map, sub_self, zero_sub]

theorem period_rescale (r speed grad : ℝ → ℝ) (a b : ℝ)
    {l : ℝ} (hl : 0 < l) :
    (∫ s in a..b, (r s / l) * (speed s / l) / (l * grad s)) =
      (∫ s in a..b, r s * speed s / grad s) / l ^ 3 := by
  calc
    _ = ∫ s in a..b, (l ^ 3)⁻¹ * (r s * speed s / grad s) := by
      apply intervalIntegral.integral_congr
      intro s _
      by_cases hg : grad s = 0
      · simp [hg]
      · field_simp [hl.ne', hg] <;> ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, div_eq_mul_inv, mul_comm]

open VortexTube

theorem transport_turn
    (F : X → X) (ω₀ ω₁ : X → X) (x : ℝ → X) (S : ℝ)
    (R : ℝ → X ≃ₗᵢ[ℝ] X)
    (hinj : Function.Injective F)
    (heqv : ∀ θ y, F (R θ y) = R θ (F y))
    (hF : ∀ q ∈ uIcc 0 S, DifferentiableAt ℝ F (x q))
    (hpush : ∀ q ∈ uIcc 0 S, fderiv ℝ F (x q) (ω₀ (x q)) = ω₁ (F (x q)))
    (hx : ∀ q ∈ uIcc 0 S, HasDerivAt x (ω₀ (x q)) q) :
    (∀ q ∈ uIcc 0 S, HasDerivAt (F ∘ x) (ω₁ (F (x q))) q) ∧
    (∀ q θ, F (x q) = R θ (F (x 0)) ↔ x q = R θ (x 0)) := by
  constructor
  · intro q hq
    rw [← hpush q hq]
    exact (hF q hq).hasFDerivAt.comp_hasDerivAt q (hx q hq)
  · intro q θ
    rw [← heqv θ (x 0)]
    exact hinj.eq_iff

theorem projected_period
    (r z Γr Γz : ℝ → ℝ) (S : ℝ)
    (hr : ∀ q ∈ uIcc 0 S, 0 < r q)
    (hreg : ∀ q ∈ uIcc 0 S, 0 < Γr q ^ 2 + Γz q ^ 2)
    (hcurl : ∀ q ∈ uIcc 0 S,
      deriv r q = -(Γz q) / r q ∧ deriv z q = Γr q / r q) :
    (∫ q in 0..S, r q * Real.sqrt ((deriv r q) ^ 2 + (deriv z q) ^ 2) /
      Real.sqrt (Γr q ^ 2 + Γz q ^ 2)) = S := by
  calc
    _ = ∫ _q in (0 : ℝ)..S, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro q hq
      change r q * Real.sqrt ((deriv r q) ^ 2 + (deriv z q) ^ 2) /
        Real.sqrt (Γr q ^ 2 + Γz q ^ 2) = 1
      obtain ⟨dr, dz⟩ := hcurl q hq
      have hp := hr q hq
      have hg := hreg q hq
      have hs : (-(Γz q) / r q) ^ 2 + (Γr q / r q) ^ 2 =
          (Γr q ^ 2 + Γz q ^ 2) / r q ^ 2 := by
        field_simp [hp.ne'] <;> ring
      rw [dr, dz, hs, Real.sqrt_div hg.le, Real.sqrt_sq hp.le]
      field_simp [hp.ne', (Real.sqrt_pos.mpr hg).ne'] <;> ring
    _ = S := by simp

theorem period_radius_length_bound
    {r speed grad : ℝ → ℝ} {a b d R : ℝ}
    (hab : a ≤ b) (hd : 0 < d) (hR : 0 ≤ R)
    (hs : IntervalIntegrable speed volume a b)
    (hi : IntervalIntegrable (fun q => r q * speed q / grad q) volume a b)
    (bounds : ∀ q ∈ Icc a b, r q ≤ R ∧ 0 ≤ speed q ∧ d ≤ grad q) :
    (∫ q in a..b, r q * speed q / grad q) ≤ (R / d) * ∫ q in a..b, speed q := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab hi (hs.const_mul _)
  intro q hq
  obtain ⟨hr, hv, hg⟩ := bounds q hq
  change r q * speed q / grad q ≤ R / d * speed q
  apply (div_le_iff₀ (hd.trans_le hg)).2
  calc
    r q * speed q ≤ R * speed q := mul_le_mul_of_nonneg_right hr hv
    _ = (R / d * speed q) * d := by field_simp [hd.ne']
    _ ≤ (R / d * speed q) * grad q :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg (div_nonneg hR hd.le) hv)

theorem material_stretch_rate {Y : ℝ → X} {w : X} {t : ℝ}
    (hY : HasDerivAt Y w t) (hn : 0 < ‖Y t‖) :
    HasDerivAt (fun s => ‖Y s‖)
      (Inner.inner ℝ w ((‖Y t‖)⁻¹ • Y t)) t := by
  convert VortexTube.tangent_norm_rate hY hn using 1
  rw [real_inner_smul_right, real_inner_comm w (Y t), div_eq_mul_inv, mul_comm]

theorem band_rate_bound {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (v k : A → X) {rate E : ℝ} (hE : 0 < E)
    (hv : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (hk : Integrable (fun x => ‖k x‖ ^ 2) μ)
    (hc : Integrable (fun x => Inner.inner ℝ (v x) (k x)) μ)
    (energy : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ E)
    (balance : rate = -(∫ x, Inner.inner ℝ (v x) (k x) ∂μ)) :
    |rate| ≤ Real.sqrt E * Real.sqrt (∫ x, ‖k x‖ ^ 2 ∂μ) := by
  let B := ∫ x, Inner.inner ℝ (v x) (k x) ∂μ
  let K := ∫ x, ‖k x‖ ^ 2 ∂μ
  have poly (a : ℝ) : (2 * a) * B ≤ a ^ 2 * E + K := by
    have point (x : A) :
        (2 * a) * Inner.inner ℝ (v x) (k x) ≤ a ^ 2 * ‖v x‖ ^ 2 + ‖k x‖ ^ 2 := by
      have hi : a * Inner.inner ℝ (v x) (k x) ≤ |a| * (‖v x‖ * ‖k x‖) := calc
        _ ≤ |a * Inner.inner ℝ (v x) (k x)| := le_abs_self _
        _ = |a| * |Inner.inner ℝ (v x) (k x)| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg a)
      have hs := sq_nonneg (|a| * ‖v x‖ - ‖k x‖)
      rw [sub_sq, mul_pow, sq_abs] at hs
      linarith only [hi, hs]
    calc
      (2 * a) * B = ∫ x, (2 * a) * Inner.inner ℝ (v x) (k x) ∂μ := by
        rw [integral_const_mul]
      _ ≤ ∫ x, a ^ 2 * ‖v x‖ ^ 2 + ‖k x‖ ^ 2 ∂μ :=
        integral_mono_ae (hc.const_mul _) ((hv.const_mul _).add hk)
          (Filter.Eventually.of_forall point)
      _ = a ^ 2 * (∫ x, ‖v x‖ ^ 2 ∂μ) + K := by
        rw [integral_add (hv.const_mul _) hk, integral_const_mul]
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left energy (sq_nonneg a)) K
  let a := B / E
  have ha : a * E = B := div_mul_cancel₀ _ hE.ne'
  have hdisc : B ^ 2 ≤ E * K := calc
    B ^ 2 = (2 * a * B - a ^ 2 * E) * E := by rw [← ha]; ring
    _ ≤ K * E := mul_le_mul_of_nonneg_right (by linarith only [poly a]) hE.le
    _ = _ := mul_comm _ _
  rw [balance, abs_neg]
  change |B| ≤ Real.sqrt E * Real.sqrt K
  calc
    |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (E * K) := Real.sqrt_le_sqrt hdisc
    _ = _ := Real.sqrt_mul hE.le K

theorem turn_length_balance
    {S a b : ℝ} (hS : 0 ≤ S) (hab : a ≤ b)
    (Y w wq ξ ξq : ℝ → ℝ → X) (R : X ≃ₗᵢ[ℝ] X)
    (hY : ∀ q ∈ uIcc 0 S, ∀ t ∈ uIcc a b, HasDerivAt (Y q) (wq q t) t)
    (hn : ∀ q ∈ uIcc 0 S, ∀ t ∈ uIcc a b, 0 < ‖Y q t‖)
    (hdir : ∀ q ∈ uIcc 0 S, ∀ t ∈ uIcc a b, ξ q t = (‖Y q t‖)⁻¹ • Y q t)
    (hw : ∀ t ∈ uIcc a b, ∀ q ∈ uIcc 0 S,
      HasDerivAt (fun s => w s t) (wq q t) q)
    (hξ : ∀ t ∈ uIcc a b, ∀ q ∈ uIcc 0 S,
      HasDerivAt (fun s => ξ s t) (ξq q t) q)
    (cw : ∀ t ∈ uIcc a b, ContinuousOn (fun q => wq q t) (uIcc 0 S))
    (cξ : ∀ t ∈ uIcc a b, ContinuousOn (fun q => ξq q t) (uIcc 0 S))
    (wend : ∀ t ∈ uIcc a b, w S t = R (w 0 t))
    (ξend : ∀ t ∈ uIcc a b, ξ S t = R (ξ 0 t))
    (ha : IntegrableOn (fun q => ‖Y q a‖) (Ioc 0 S))
    (hb : IntegrableOn (fun q => ‖Y q b‖) (Ioc 0 S))
    (it : ∀ q ∈ uIcc 0 S, IntervalIntegrable
      (fun t => Inner.inner ℝ (wq q t) (ξ q t)) volume a b)
    (ip : Integrable (Function.uncurry (fun q t => Inner.inner ℝ (wq q t) (ξ q t)))
      ((volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc a b)))) :
    (∫ q in 0..S, ‖Y q b‖) - (∫ q in 0..S, ‖Y q a‖) =
      -(∫ t in a..b, ∫ q in 0..S, Inner.inner ℝ (w q t) (ξq q t)) := by
  let G := fun q t => Inner.inner ℝ (wq q t) (ξ q t)
  have time_step (q : ℝ) (hq : q ∈ uIcc 0 S) :
      (∫ t in a..b, G q t) = ‖Y q b‖ - ‖Y q a‖ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ‖Y q t‖) _ (it q hq)
    intro t ht
    change HasDerivAt (fun s => ‖Y q s‖) (Inner.inner ℝ (wq q t) (ξ q t)) t
    rw [hdir q hq t ht]
    convert tangent_norm_rate (hY q hq t ht) (hn q hq t ht) using 1
    rw [real_inner_smul_right, real_inner_comm (wq q t) (Y q t), div_eq_mul_inv, mul_comm]
  have turn_step (t : ℝ) (ht : t ∈ uIcc a b) :
      (∫ q in 0..S, G q t) = -(∫ q in 0..S, Inner.inner ℝ (w q t) (ξq q t)) := by
    have he := line_integration_by_parts (hw t ht) (hξ t ht) (cw t ht) (cξ t ht)
    rw [wend t ht, ξend t ht, R.inner_map_map, sub_self, zero_sub] at he
    exact he
  simp only [intervalIntegral.integral_of_le hS, intervalIntegral.integral_of_le hab]
  rw [← integral_sub hb ha]
  calc
    _ = ∫ q in Ioc 0 S, ∫ t in Ioc a b, G q t := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro q hq
      have hq' : q ∈ uIcc 0 S := by
        rw [uIcc_of_le hS]
        exact ⟨hq.1.le, hq.2⟩
      simpa only [intervalIntegral.integral_of_le hab] using (time_step q hq').symm
    _ = ∫ t in Ioc a b, ∫ q in Ioc 0 S, G q t := integral_integral_swap ip
    _ = _ := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have ht' : t ∈ uIcc a b := by
        rw [uIcc_of_le hab]
        exact ⟨ht.1.le, ht.2⟩
      simpa only [intervalIntegral.integral_of_le hS] using turn_step t ht'

theorem enclosed_content_rate_zero
    {r rq zq ur uz uzq ψ : ℝ → ℝ} {S : ℝ}
    (hr : ∀ q ∈ uIcc 0 S, HasDerivAt r (rq q) q)
    (hu : ∀ q ∈ uIcc 0 S, HasDerivAt uz (uzq q) q)
    (hψ : ∀ q ∈ uIcc 0 S,
      HasDerivAt ψ (r q * (uz q * rq q - ur q * zq q)) q)
    (hi : IntervalIntegrable (fun q => 2 * r q * ur q * zq q + r q ^ 2 * uzq q)
      volume 0 S)
    (rend : r S = r 0) (uend : uz S = uz 0) (ψend : ψ S = ψ 0) :
    (∫ q in 0..S, 2 * r q * ur q * zq q + r q ^ 2 * uzq q) = 0 := by
  let F := fun q => r q ^ 2 * uz q - 2 * ψ q
  have hd (q : ℝ) (hq : q ∈ uIcc 0 S) :
      HasDerivAt F (2 * r q * ur q * zq q + r q ^ 2 * uzq q) q := by
    convert (((hr q hq).pow 2).mul (hu q hq)).sub ((hψ q hq).const_mul 2) using 1 <;>
      first | rfl | (norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) hd hi]
  simp only [F, rend, uend, ψend, sub_self]

theorem enclosed_content_bound
    {r zq speed : ℝ → ℝ} {a b R : ℝ} (hab : a ≤ b)
    (hs : IntervalIntegrable speed volume a b)
    (hi : IntervalIntegrable (fun q => r q ^ 2 * zq q) volume a b)
    (bounds : ∀ q ∈ Icc a b, 0 ≤ r q ∧ r q ≤ R ∧ 0 ≤ speed q ∧ zq q ≤ speed q) :
    (∫ q in a..b, r q ^ 2 * zq q) ≤ R ^ 2 * ∫ q in a..b, speed q := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab hi (hs.const_mul _)
  intro q hq
  obtain ⟨hr, hR, hv, hz⟩ := bounds q hq
  exact (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hR 2) hv)

theorem turn_volume_jacobian {r Γr Γz rg zg rq zq : ℝ} (hr : 0 < r)
    (hlevel : Γr * rg + Γz * zg = 1)
    (hqr : rq = -Γz / r) (hqz : zq = Γr / r) :
    r * (rg * zq - rq * zg) = 1 := by
  calc
    _ = Γr * rg + Γz * zg := by
      rw [hqr, hqz]
      field_simp [hr.ne'] <;> ring
    _ = 1 := hlevel

theorem near_axis_band_budget {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (v : A → X) (Γ r W : A → ℝ)
    {g ρ Ω E : ℝ} (hg : 0 ≤ g) (hΩ : 0 ≤ Ω)
    (hcore : ∀ᵐ x ∂μ, g ≤ |Γ x| ∧ |Γ x| ≤ r x * ‖v x‖ ∧ r x ≤ ρ)
    (hv : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (hE : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ E)
    (hW : Integrable W μ) (hpeak : ∀ᵐ x ∂μ, W x ≤ Ω) :
    μ.real univ * g ^ 2 ≤ ρ ^ 2 * E ∧
      (∫ x, W x ∂μ) * g ^ 2 ≤ Ω * (ρ ^ 2 * E) := by
  have hp : ∀ᵐ x ∂μ, g ^ 2 ≤ ρ ^ 2 * ‖v x‖ ^ 2 := by
    filter_upwards [hcore] with x hx
    have h := hx.1.trans (hx.2.1.trans
      (mul_le_mul_of_nonneg_right hx.2.2 (norm_nonneg _)))
    simpa only [mul_pow] using pow_le_pow_left₀ hg h 2
  have hm : μ.real univ * g ^ 2 ≤ ρ ^ 2 * E := calc
    _ = ∫ _x : A, g ^ 2 ∂μ := by simp only [integral_const, smul_eq_mul]
    _ ≤ ∫ x, ρ ^ 2 * ‖v x‖ ^ 2 ∂μ :=
      integral_mono_ae (integrable_const _) (hv.const_mul _) hp
    _ = ρ ^ 2 * (∫ x, ‖v x‖ ^ 2 ∂μ) := by rw [integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
  have hw : (∫ x, W x ∂μ) ≤ μ.real univ * Ω := by
    simpa only [integral_const, smul_eq_mul] using
      (integral_mono_ae hW (integrable_const Ω) hpeak)
  refine ⟨hm, ?_⟩
  calc
    _ ≤ (μ.real univ * Ω) * g ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = Ω * (μ.real univ * g ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hΩ

end MaterialTurn
```
