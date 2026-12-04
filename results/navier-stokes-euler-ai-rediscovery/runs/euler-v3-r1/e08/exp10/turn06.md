```lean
namespace TwoSnapshot

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem stretching_lower {z w : ℝ → X} {G g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (dz : ∀ t ∈ uIcc a b, HasDerivAt z (w t) t)
    (dG : ∀ t ∈ uIcc a b, HasDerivAt G (g t) t)
    (cg : ContinuousOn g (uIcc a b))
    (strain : ∀ t ∈ Ioo a b, ‖w t‖ ≤ g t * ‖z t‖) :
    Real.exp (-(∫ t in a..b, g t)) * ‖z a‖ ≤ ‖z b‖ := by
  let P := fun t => Real.exp (2 * G t) * ‖z t‖ ^ 2
  let D := fun t => 2 * Real.exp (2 * G t) *
    (g t * ‖z t‖ ^ 2 + Inner.inner ℝ (z t) (w t))
  have sub : Icc a b ⊆ uIcc a b := by rw [uIcc_of_le hab.le]
  have cz : ContinuousOn z (Icc a b) :=
    fun t ht => (dz t (sub ht)).continuousAt.continuousWithinAt
  have cG : ContinuousOn G (Icc a b) :=
    fun t ht => (dG t (sub ht)).continuousAt.continuousWithinAt
  have cp : ContinuousOn P (Icc a b) := by dsimp only [P]; fun_prop
  have dp (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt P (D t) t := by
    have hu := sub (show t ∈ Icc a b from ⟨ht.1.le, ht.2.le⟩)
    convert (((dG t hu).const_mul 2).exp.mul (dz t hu).norm_sq) using 1 <;>
      first | rfl | (simp only [D, real_inner_comm (w t) (z t), smul_eq_mul]; ring)
  obtain ⟨s, hs, hder⟩ := exists_hasDerivAt_eq_slope P D hab cp dp
  have hinner : -Inner.inner ℝ (z s) (w s) ≤ ‖z s‖ * ‖w s‖ := by
    simpa using real_inner_le_norm (z s) (-(w s))
  have hsign : 0 ≤ g s * ‖z s‖ ^ 2 + Inner.inner ℝ (z s) (w s) := by
    nlinarith only [hinner, mul_le_mul_of_nonneg_left (strain s hs) (norm_nonneg (z s))]
  have hD : 0 ≤ D s := mul_nonneg (by positivity) hsign
  have hslope := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hder
  have hp : P a ≤ P b := by
    linarith only [hslope, mul_nonneg hD (sub_nonneg.mpr hab.le)]
  have heq (t : ℝ) : P t = (Real.exp (G t) * ‖z t‖) ^ 2 := by
    dsimp only [P]
    rw [two_mul, Real.exp_add, mul_pow] <;> ring
  rw [heq a, heq b] at hp
  have hroot : Real.exp (G a) * ‖z a‖ ≤ Real.exp (G b) * ‖z b‖ := by
    by_contra! bad
    exact (not_lt_of_ge hp) (pow_lt_pow_left₀ bad (by positivity) (by decide : (2 : ℕ) ≠ 0))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dG cg.intervalIntegrable,
    neg_sub, Real.exp_sub, div_mul_eq_mul_div]
  exact (div_le_iff₀ (Real.exp_pos _)).2 (hroot.trans_eq (mul_comm _ _))

theorem mass_from_mean_cost {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] {D z : A → ℝ} {K δ : ℝ}
    (hδ : 0 ≤ δ) (iD : Integrable D μ) (iz : Integrable z μ)
    (pointwise : ∀ᵐ x ∂μ, δ * Real.exp (-D x) ≤ z x)
    (budget : (∫ x, D x ∂μ) ≤ μ.real univ * K) :
    μ.real univ * δ * Real.exp (-K) ≤ ∫ x, z x ∂μ := by
  let c := δ * Real.exp (-K)
  have hc : 0 ≤ c := mul_nonneg hδ (Real.exp_pos _).le
  have hp : ∀ᵐ x ∂μ, c * ((1 + K) - D x) ≤ z x := by
    filter_upwards [pointwise] with x hx
    calc
      _ = c * ((K - D x) + 1) := by ring
      _ ≤ c * Real.exp (K - D x) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc
      _ = δ * Real.exp (-D x) := by
        dsimp only [c]
        rw [mul_assoc, ← Real.exp_add, show -K + (K - D x) = -D x by ring]
      _ ≤ _ := hx
  have h := integral_mono_ae (((integrable_const (1 + K)).sub iD).const_mul c) iz hp
  change (∫ x, c * ((1 + K) - D x) ∂μ) ≤ _ at h
  rw [integral_const_mul, integral_sub (integrable_const _) iD,
    integral_const, smul_eq_mul] at h
  calc
    μ.real univ * δ * Real.exp (-K) = c * μ.real univ := by dsimp only [c]; ring
    _ ≤ c * (μ.real univ * (1 + K) - ∫ x, D x ∂μ) :=
      mul_le_mul_of_nonneg_left (by linarith only [budget]) hc
    _ ≤ _ := h

theorem strain_average {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (hm : 0 < μ.real univ) {f : A → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hf : Integrable f μ) (hs : Integrable (fun x => f x ^ 2) μ)
    (he : (∫ x, f x ^ 2 ∂μ) ≤ K ^ 2) :
    (∫ x, f x ∂μ) ≤ Real.sqrt (μ.real univ) * K := by
  let m := μ.real univ
  let a := (∫ x, f x ∂μ) / m
  have ha : m * a = ∫ x, f x ∂μ := by
    dsimp only [a]
    field_simp [show m ≠ 0 from hm.ne']
  have hp : ∀ᵐ x ∂μ, (2*a) * f x ≤ f x ^ 2 + a ^ 2 :=
    Filter.Eventually.of_forall (fun x => by nlinarith only [sq_nonneg (f x - a)])
  have h := integral_mono_ae (hf.const_mul (2*a)) (hs.add (integrable_const (a^2))) hp
  change (∫ x, (2*a) * f x ∂μ) ≤ ∫ x, f x ^ 2 + a ^ 2 ∂μ at h
  rw [integral_const_mul, integral_add hs (integrable_const _),
    integral_const, smul_eq_mul] at h
  change (2*a) * (∫ x, f x ∂μ) ≤ (∫ x, f x ^ 2 ∂μ) + m * a ^ 2 at h
  rw [← ha] at h
  have hb : (∫ x, f x ∂μ) ^ 2 ≤ m * K ^ 2 := by
    rw [← ha]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ m from hm.le),
      mul_le_mul_of_nonneg_left he (show 0 ≤ m from hm.le)]
  have heq : (Real.sqrt m * K) ^ 2 = m * K ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ m from hm.le)]
  rw [← heq] at hb
  by_contra! bad
  exact (not_lt_of_ge hb) (pow_lt_pow_left₀ bad
    (mul_nonneg (Real.sqrt_nonneg _) hK) (by decide : (2 : ℕ) ≠ 0))

theorem material_L2_floor {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (hm : 0 < μ.real univ)
    {z w : A → ℝ → X} {G g : A → ℝ → ℝ} {K : ℝ → ℝ}
    {a b δ : ℝ} (hab : a < b) (hδ : 0 ≤ δ)
    (seed : ∀ᵐ x ∂μ, δ ≤ ‖z x a‖)
    (dz : ∀ᵐ x ∂μ, ∀ t ∈ uIcc a b, HasDerivAt (z x) (w x t) t)
    (dG : ∀ᵐ x ∂μ, ∀ t ∈ uIcc a b, HasDerivAt (G x) (g x t) t)
    (cg : ∀ᵐ x ∂μ, ContinuousOn (g x) (uIcc a b))
    (strain : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b, ‖w x t‖ ≤ g x t * ‖z x t‖)
    (iz : Integrable (fun x => ‖z x b‖) μ)
    (iD : Integrable (fun x => ∫ t in a..b, g x t) μ)
    (ip : Integrable (Function.uncurry g) (μ.prod (volume.restrict (Ioc a b))))
    (it : IntervalIntegrable (fun t => ∫ x, g x t ∂μ) volume a b)
    (iK : IntervalIntegrable K volume a b)
    (slice : ∀ t ∈ Icc a b, 0 ≤ K t ∧ Integrable (fun x => g x t) μ ∧
      Integrable (fun x => g x t ^ 2) μ ∧ (∫ x, g x t ^ 2 ∂μ) ≤ K t ^ 2) :
    μ.real univ * δ * Real.exp (-((∫ t in a..b, K t) / Real.sqrt (μ.real univ))) ≤
      ∫ x, ‖z x b‖ ∂μ := by
  apply mass_from_mean_cost μ hδ iD iz
  · filter_upwards [seed, dz, dG, cg, strain] with x h₀ h₁ h₂ h₃ h₄
    rw [mul_comm δ]
    exact (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le).trans
      (stretching_lower hab h₁ h₂ h₃ h₄)
  · let m := μ.real univ
    have swap : (∫ x, (∫ t in a..b, g x t) ∂μ) =
        ∫ t in a..b, ∫ x, g x t ∂μ := by
      simp only [intervalIntegral.integral_of_le hab.le]
      exact integral_integral_swap ip
    rw [swap]
    have estimate := intervalIntegral.integral_mono_on hab.le it
      (iK.const_mul (Real.sqrt m)) (fun t ht => by
        obtain ⟨h₁,h₂,h₃,h₄⟩ := slice t ht
        exact strain_average μ hm h₁ h₂ h₃ h₄)
    change (∫ t in a..b, ∫ x, g x t ∂μ) ≤ ∫ t in a..b, Real.sqrt m * K t at estimate
    rw [intervalIntegral.integral_const_mul] at estimate
    apply estimate.trans_eq
    change Real.sqrt m * (∫ t in a..b, K t) = m * ((∫ t in a..b, K t) / Real.sqrt m)
    rw [← mul_div_assoc, eq_div_iff (Real.sqrt_pos.mpr hm).ne']
    calc
      _ = (Real.sqrt m) ^ 2 * (∫ t in a..b, K t) := by ring
      _ = _ := by rw [Real.sq_sqrt (show 0 ≤ m from hm.le)]

end TwoSnapshot
```
