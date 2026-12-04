```lean
namespace TwoSnapshot

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem exit_action {Z w : ℝ → X} {S R r : ℝ}
    (hS : 0 < S) (hr : r ≤ R) (hstart : ‖Z 0‖ ≤ r)
    (hexit : ∃ s ∈ Icc 0 S, R ≤ ‖Z s‖)
    (cw : ContinuousOn w (uIcc 0 S))
    (hw : ∀ t ∈ uIcc 0 S, HasDerivAt Z (w t) t) :
    (R - r) ^ 2 ≤ S * ∫ t in 0..S, ‖w t‖ ^ 2 := by
  obtain ⟨s, hs, hfar⟩ := hexit
  have h₁ : uIcc 0 s ⊆ uIcc 0 S := by
    rw [uIcc_of_le hs.1, uIcc_of_le hS.le]
    exact Icc_subset_Icc le_rfl hs.2
  have h₂ : uIcc s S ⊆ uIcc 0 S := by
    rw [uIcc_of_le hs.2, uIcc_of_le hS.le]
    exact Icc_subset_Icc hs.1 le_rfl
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t ht => hw t (h₁ ht)) (cw.mono h₁).intervalIntegrable
  have hn : ‖Z s - Z 0‖ ≤ ∫ t in 0..s, ‖w t‖ := by
    rw [← he]
    exact intervalIntegral.norm_integral_le_integral_norm hs.1
  have ha : (∫ t in 0..s, ‖w t‖) + (∫ t in s..S, ‖w t‖) =
      ∫ t in 0..S, ‖w t‖ :=
    intervalIntegral.integral_add_adjacent_intervals
      (cw.norm.mono h₁).intervalIntegrable (cw.norm.mono h₂).intervalIntegrable
  have hpos : 0 ≤ ∫ t in s..S, ‖w t‖ :=
    intervalIntegral.integral_nonneg hs.2 (fun t _ => norm_nonneg _)
  have hd : R - r ≤ ∫ t in 0..S, ‖w t‖ := by
    linarith only [norm_sub_norm_le (Z s) (Z 0), hstart, hfar, hn, ha, hpos]
  have hc := VortexTube.projected_time_action hS cw.norm
  simpa only [sub_zero] using (pow_le_pow_left₀ (sub_nonneg.mpr hr) hd 2).trans hc

theorem exit_volume {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (Z w : A → ℝ → X) {S R r E : ℝ} (hS : 0 < S) (hr : r < R)
    (start : ∀ᵐ x ∂μ, ‖Z x 0‖ ≤ r)
    (exits : ∀ᵐ x ∂μ, ∃ t ∈ Icc 0 S, R ≤ ‖Z x t‖)
    (cw : ∀ᵐ x ∂μ, ContinuousOn (w x) (uIcc 0 S))
    (hw : ∀ᵐ x ∂μ, ∀ t ∈ uIcc 0 S, HasDerivAt (Z x) (w x t) t)
    (ia : Integrable (fun x => ∫ t in 0..S, ‖w x t‖ ^ 2) μ)
    (ip : Integrable (Function.uncurry (fun x t => ‖w x t‖ ^ 2))
      (μ.prod (volume.restrict (Ioc 0 S))))
    (it : IntervalIntegrable (fun t => ∫ x, ‖w x t‖ ^ 2 ∂μ) volume 0 S)
    (rate : ∀ t ∈ Icc 0 S, (∫ x, ‖w x t‖ ^ 2 ∂μ) ≤ E * Real.exp (-2 * t)) :
    μ.real univ ≤ E * S * (1 - Real.exp (-2 * S)) / (2 * (R - r) ^ 2) := by
  have hpt : ∀ᵐ x ∂μ, (R - r) ^ 2 ≤ S * ∫ t in 0..S, ‖w x t‖ ^ 2 := by
    filter_upwards [start, exits, cw, hw] with x hx hx' cx dx
    exact exit_action hS hr.le hx hx' cx dx
  have hagg := integral_mono_ae (integrable_const ((R - r) ^ 2) (μ := μ))
    (ia.const_mul S) hpt
  simp only [integral_const, smul_eq_mul, integral_const_mul] at hagg
  have hs : (∫ x, (∫ t in 0..S, ‖w x t‖ ^ 2) ∂μ) =
      ∫ t in 0..S, ∫ x, ‖w x t‖ ^ 2 ∂μ := by
    simp only [intervalIntegral.integral_of_le hS.le]
    exact integral_integral_swap ip
  rw [hs] at hagg
  have ce : Continuous (fun t : ℝ => E * Real.exp (-2 * t)) := by fun_prop
  have hupper := intervalIntegral.integral_mono_on hS.le it (ce.intervalIntegrable 0 S) rate
  have hd (t : ℝ) (_ : t ∈ uIcc 0 S) :
      HasDerivAt (fun s : ℝ => (-E / 2) * Real.exp (-2 * s))
        (E * Real.exp (-2 * t)) t := by
    convert (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp.const_mul (-E / 2)) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ce.intervalIntegrable 0 S)] at hupper
  simp only [mul_zero, Real.exp_zero, mul_one] at hupper
  apply (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hr)))).2
  nlinarith only [hagg, mul_le_mul_of_nonneg_left hupper hS.le]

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

end TwoSnapshot
```
