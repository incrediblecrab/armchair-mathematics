```lean
namespace TwoSnapshot

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem power_subadd {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq : 0 < q) (hq₁ : q ≤ 1) :
    (x + y) ^ q ≤ x ^ q + y ^ q := by
  first
  | exact Real.rpow_add_le_add_rpow hx hy hq.le hq₁
  | have hs : 0 ≤ x + y := add_nonneg hx hy
    rcases hs.eq_or_lt with he | hp
    · have h₁ : x = 0 := by linarith
      have h₂ : y = 0 := by linarith
      simp [h₁, h₂, Real.zero_rpow hq.ne']
    have part (z : ℝ) (hz : 0 ≤ z) (hle : z ≤ x + y) :
        z / (x + y) ≤ z ^ q / (x + y) ^ q := by
      rw [← Real.div_rpow hz hp.le]
      rcases hz.eq_or_lt with he | hz'
      · simp [← he, Real.zero_rpow hq.ne']
      calc
        z / (x + y) = (z / (x + y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (div_pos hz' hp)
          ((div_le_one hp).2 hle) hq₁
    have h : (1 : ℝ) ≤ (x ^ q + y ^ q) / (x + y) ^ q := calc
      1 = x / (x + y) + y / (x + y) := by rw [← add_div, div_self hp.ne']
      _ ≤ _ := by
        rw [add_div]
        exact add_le_add (part x hx (by linarith)) (part y hy (by linarith))
    simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos hp q)).mp h

theorem mismatch {μ : Measure X} {u w : X → X} {q : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (cu : Continuous u) (cw : Continuous w)
    (iu : Integrable (fun x => ‖u x‖ ^ q) μ)
    (iw : Integrable (fun x => ‖w x‖ ^ q) μ) :
    (∫ x, ‖u x‖ ^ q ∂μ) - (∫ x, ‖w x‖ ^ q ∂μ) ≤
      ∫ x, ‖u x - w x‖ ^ q ∂μ := by
  have hp (a b : X) : ‖a - b‖ ^ q ≤ ‖a‖ ^ q + ‖b‖ ^ q :=
    (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq.le).trans
      (power_subadd (norm_nonneg _) (norm_nonneg _) hq hq₁)
  have hc : Continuous (fun x => ‖u x - w x‖ ^ q) := by
    fun_prop (disch := positivity)
  have idiff : Integrable (fun x => ‖u x - w x‖ ^ q) μ := by
    apply (iu.add iw).mono' hc.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Pi.add_apply] using hp (u x) (w x)
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ ∫ x, ‖u x - w x‖ ^ q + ‖w x‖ ^ q ∂μ := by
      apply integral_mono iu (idiff.add iw)
      intro x
      simpa only [sub_neg_eq_add, sub_add_cancel, norm_neg] using hp (u x - w x) (-(w x))
    _ = _ := integral_add idiff iw

theorem positive_gap_near_zero {λ₀ κ L : ℝ} (hλ : 0 < λ₀)
    (hshrink : λ₀ < 1) (hκ : 0 < κ) :
    ∀ᶠ q : ℝ in nhds 0, λ₀ ^ 3 * κ ^ q < Real.exp (-q * L) := by
  have ho : IsOpen {q : ℝ | λ₀ ^ 3 * κ ^ q < Real.exp (-q * L)} := by
    apply isOpen_lt
    · simp_rw [Real.rpow_def_of_pos hκ]
      fun_prop
    · fun_prop
  apply ho.mem_nhds
  change λ₀ ^ 3 * κ ^ (0 : ℝ) < Real.exp (-(0 : ℝ) * L)
  simpa using (pow_lt_pow_left₀ hshrink hλ.le (by decide : (3 : ℕ) ≠ 0) :
    λ₀ ^ 3 < (1 : ℝ) ^ 3)

end TwoSnapshot

#check MeasureTheory.MeasurePreserving.integral_comp
#check MeasureTheory.Measure.integral_comp_smul
#check MeasureTheory.integral_sub_right_eq_self
```
