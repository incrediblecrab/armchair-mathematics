```lean
theorem volterra_product_error {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs : ∀ j ∈ s, ‖f j‖ ≤ 1 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hgs : ∀ j ∈ s, ‖g j‖ ≤ 1 := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hprod : ‖∏ j ∈ s, g j‖ ≤ 1 := by
      rw [norm_prod]
      simpa using Finset.prod_le_prod (fun j (_ : j ∈ s) => norm_nonneg (g j)) hgs
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = ‖(f i - g i) * (∏ j ∈ s, g j) +
          f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ ‖f i - g i‖ * 1 + 1 * (∑ j ∈ s, ‖f j - g j‖) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
          (mul_le_mul (hf i (Finset.mem_insert_self ..)) (ih hfs hgs)
            (norm_nonneg _) zero_le_one)
      _ = _ := by ring

theorem volterra_exp_step (t : ℝ) (ht : 0 ≤ t) :
    |Real.exp (-t) - (1 - t)| ≤ t ^ 2 := by
  have hlo := Real.add_one_le_exp (-t)
  have hhi := Real.add_one_le_exp t
  have hp := Real.exp_pos (-t)
  have hle : (t + 1) * Real.exp (-t) ≤ 1 := by
    simpa [← Real.exp_add] using mul_le_mul_of_nonneg_right hhi hp.le
  rw [abs_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hlo ht]

theorem volterra_spectral_factor (w : ℂ) (hw : 0 ≤ w.re) :
    ‖(1 - (starRingEnd ℂ) w) / (1 + w)‖ ≤ 1 ∧
    ‖(1 - (starRingEnd ℂ) w) / (1 + w) - (Real.exp (-(2 * w.re)) : ℂ)‖ ≤
      6 * w.re * ‖w‖ := by
  have hd : 1 ≤ ‖1 + w‖ := by
    have h := (le_abs_self (1 + w).re).trans (Complex.abs_re_le_norm (1 + w))
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  have hd' : 0 < ‖1 + w‖ := lt_of_lt_of_le zero_lt_one hd
  have hn := norm_pos_iff.mp hd'
  have hre : w.re ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w)
  let t := 2 * w.re
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have heq : (t : ℂ) = w + (starRingEnd ℂ) w := (Complex.add_conj w).symm
  have hnum : ‖1 - (starRingEnd ℂ) w‖ ≤ ‖1 + w‖ := by
    have h1 := Complex.sq_norm (1 - (starRingEnd ℂ) w)
    have h2 := Complex.sq_norm (1 + w)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im] at h1 h2
    nlinarith [norm_nonneg (1 + w)]
  constructor
  · rw [norm_div, div_le_one hd']
    exact hnum
  · let f := (1 - (starRingEnd ℂ) w) / (1 + w)
    have hid : f - (1 - (t : ℂ)) = (t : ℂ) * w / (1 + w) := by
      dsimp [f]
      rw [heq]
      field_simp [hn]
      <;> ring
    have hfirst : ‖f - (1 - (t : ℂ))‖ ≤ t * ‖w‖ := by
      rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      exact div_le_self (mul_nonneg ht (norm_nonneg _)) hd
    have hsecond : ‖(1 - (t : ℂ)) - (Real.exp (-t) : ℂ)‖ ≤ t ^ 2 := by
      rw [show (1 - (t : ℂ)) - (Real.exp (-t) : ℂ) =
        (((1 - t) - Real.exp (-t) : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact volterra_exp_step t ht
    calc
      ‖f - (Real.exp (-t) : ℂ)‖ ≤
          ‖f - (1 - (t : ℂ))‖ + ‖(1 - (t : ℂ)) - (Real.exp (-t) : ℂ)‖ :=
        norm_sub_le _ _ _
      _ ≤ t * ‖w‖ + t ^ 2 := add_le_add hfirst hsecond
      _ ≤ 6 * w.re * ‖w‖ := by
        dsimp [t]
        nlinarith [mul_le_mul_of_nonneg_left hre hw]
```
