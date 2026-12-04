```lean
theorem volterra_unit_product {ι : Type} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) : ‖∏ i ∈ s, g i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, norm_mul]
    have hs := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    simpa using mul_le_mul (hg i (Finset.mem_insert_self ..)) hs (norm_nonneg _) zero_le_one

theorem volterra_product_error {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs : ∀ j ∈ s, ‖f j‖ ≤ 1 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hgs : ∀ j ∈ s, ‖g j‖ ≤ 1 := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = ‖(f i - g i) * (∏ j ∈ s, g j) +
          f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ ‖f i - g i‖ * 1 + 1 * (∑ j ∈ s, ‖f j - g j‖) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (volterra_unit_product s g hgs) (norm_nonneg _))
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
      field_simp [hn] <;> ring
    have hfirst : ‖f - (1 - (t : ℂ))‖ ≤ t * ‖w‖ := by
      rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      exact div_le_self (mul_nonneg ht (norm_nonneg _)) hd
    have hsecond : ‖(1 - (t : ℂ)) - (Real.exp (-t) : ℂ)‖ ≤ t ^ 2 := by
      rw [show (1 - (t : ℂ)) - (Real.exp (-t) : ℂ) =
        (((1 - t) - Real.exp (-t) : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact volterra_exp_step t ht
    calc
      ‖f - (Real.exp (-t) : ℂ)‖ =
          ‖(f - (1 - (t : ℂ))) + ((1 - (t : ℂ)) - (Real.exp (-t) : ℂ))‖ := by
            congr 1
            abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ t * ‖w‖ + t ^ 2 := add_le_add hfirst hsecond
      _ ≤ 6 * w.re * ‖w‖ := by
        dsimp [t]
        nlinarith [mul_le_mul_of_nonneg_left hre hw]

theorem volterra_divisor_product_estimate {ι : Type} (s : Finset ι) (w : ι → ℂ)
    (R : ℝ) (hpos : ∀ i ∈ s, 0 ≤ (w i).re) (hR : ∀ i ∈ s, ‖w i‖ ≤ R) :
    ‖(∏ i ∈ s, (1 - (starRingEnd ℂ) (w i)) / (1 + w i)) -
      (Real.exp (-(2 * ∑ i ∈ s, (w i).re)) : ℂ)‖ ≤
        (6 * R) * ∑ i ∈ s, (w i).re := by
  let f (i : ι) := (1 - (starRingEnd ℂ) (w i)) / (1 + w i)
  let g (i : ι) : ℂ := Real.exp (-(2 * (w i).re))
  have hg (i : ι) (hi : i ∈ s) : ‖g i‖ ≤ 1 := by
    rw [show ‖g i‖ = Real.exp (-(2 * (w i).re)) by
      simp [g, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]]
    exact Real.exp_le_one_iff.mpr (by linarith [hpos i hi])
  have he : (Real.exp (-(2 * ∑ i ∈ s, (w i).re)) : ℂ) = ∏ i ∈ s, g i := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
    rfl
  rw [he]
  calc
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ :=
      volterra_product_error s f g (fun i hi => (volterra_spectral_factor _ (hpos i hi)).1) hg
    _ ≤ ∑ i ∈ s, 6 * R * (w i).re := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (volterra_spectral_factor _ (hpos i hi)).2
      have hb := mul_le_mul_of_nonneg_left (hR i hi)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (hpos i hi))
      exact h.trans (by linarith [show 6 * (w i).re * R = 6 * R * (w i).re by ring])
    _ = _ := (Finset.mul_sum ..).symm
```
