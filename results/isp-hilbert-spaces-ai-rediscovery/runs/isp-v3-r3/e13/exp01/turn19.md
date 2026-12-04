```lean
private theorem schur_factor_error (w : ℂ) (hw : 0 ≤ w.re) :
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
    have hexp : |Real.exp (-t) - (1 - t)| ≤ t ^ 2 := by
      have hlo := Real.add_one_le_exp (-t)
      have hhi := Real.add_one_le_exp t
      have hp := Real.exp_pos (-t)
      have hle : (t + 1) * Real.exp (-t) ≤ 1 := by
        simpa [← Real.exp_add] using mul_le_mul_of_nonneg_right hhi hp.le
      rw [abs_of_nonneg (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hlo ht]
    have hsecond : ‖(1 - (t : ℂ)) - (Real.exp (-t) : ℂ)‖ ≤ t ^ 2 := by
      rw [show (1 - (t : ℂ)) - (Real.exp (-t) : ℂ) =
        (((1 - t) - Real.exp (-t) : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hexp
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
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := hpos i (Finset.mem_insert_self ..)
    have hfi := schur_factor_error (w i) hp
    have hfR := hR i (Finset.mem_insert_self ..)
    have hs := ih (fun j hj => hpos j (Finset.mem_insert_of_mem hj))
      (fun j hj => hR j (Finset.mem_insert_of_mem hj))
    let S := ∑ j ∈ s, (w j).re
    have hS : 0 ≤ S := Finset.sum_nonneg fun j hj => hpos j (Finset.mem_insert_of_mem hj)
    let E : ℂ := Real.exp (-(2 * S))
    have hE : ‖E‖ ≤ 1 := by
      change ‖((Real.exp (-(2 * S)) : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    let e : ℂ := Real.exp (-(2 * (w i).re))
    let f (j : ι) := (1 - (starRingEnd ℂ) (w j)) / (1 + w j)
    let A := ∏ j ∈ s, f j
    have hsplit : (Real.exp (-(2 * ((w i).re + S))) : ℂ) = e * E := by
      rw [mul_add, neg_add, Real.exp_add, Complex.ofReal_mul]
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    change ‖f i * A - (Real.exp (-(2 * ((w i).re + S))) : ℂ)‖ ≤ _
    rw [hsplit]
    calc
      _ = ‖f i * (A - E) + (f i - e) * E‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 * (6 * R * S) + (6 * (w i).re * ‖w i‖) * 1 := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hfi.1 hs (norm_nonneg _) zero_le_one)
          (mul_le_mul hfi.2 hE (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        change _ ≤ 6 * R * ((w i).re + S)
        nlinarith [mul_le_mul_of_nonneg_left hfR hp]

open Filter Topology in
theorem volterra_divisor_products_tendsto
    {ι : Type} (d : ℕ → Finset ι) (w : ℕ → ι → ℂ) (R : ℕ → ℝ) (L : ℝ)
    (hpos : ∀ n i, i ∈ d n → 0 ≤ (w n i).re)
    (hR : ∀ n i, i ∈ d n → ‖w n i‖ ≤ R n)
    (hsmall : Tendsto R atTop (𝓝 0))
    (hmass : Tendsto (fun n => ∑ i ∈ d n, (w n i).re) atTop (𝓝 L)) :
    Tendsto (fun n => ∏ i ∈ d n, (1 - (starRingEnd ℂ) (w n i)) / (1 + w n i))
      atTop (𝓝 (Real.exp (-(2 * L)) : ℂ)) := by
  let mass (n : ℕ) := ∑ i ∈ d n, (w n i).re
  let prod (n : ℕ) := ∏ i ∈ d n, (1 - (starRingEnd ℂ) (w n i)) / (1 + w n i)
  let E (t : ℝ) : ℂ := Real.exp (-(2 * t))
  have hm : Tendsto mass atTop (𝓝 L) := hmass
  have hc : Continuous E := by dsimp [E]; fun_prop
  have hbound : Tendsto (fun n => 6 * R n * mass n) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (6 : ℝ)) atTop (𝓝 6)).mul hsmall).mul hm)
  have he : Tendsto (fun n => prod n - E (mass n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => volterra_divisor_product_estimate (d n) (w n) (R n) (hpos n) (hR n)) hbound
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    he.add ((hc.tendsto L).comp hm)
```
