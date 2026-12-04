```lean
theorem volterra_schur_prefix_identity
    (lam h z : ℕ → ℂ) (s : ℝ) (N : ℕ)
    (hdiag : ∀ i < N, (starRingEnd ℂ) (h i) * h i = lam i + (starRingEnd ℂ) (lam i))
    (hden : ∀ i < N, 1 + (s : ℂ) * lam i ≠ 0)
    (hsolve : ∀ i < N, (1 + (s : ℂ) * lam i) * z i =
      h i * (1 - (s : ℂ) * ∑ j ∈ Finset.range i, (starRingEnd ℂ) (h j) * z j)) :
    ∀ d ≤ N, 1 - (s : ℂ) * ∑ j ∈ Finset.range d, (starRingEnd ℂ) (h j) * z j =
      ∏ j ∈ Finset.range d, (1 - (s : ℂ) * (starRingEnd ℂ) (lam j)) /
        (1 + (s : ℂ) * lam j) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro hle
    have hd : d < N := hle
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih (by omega)]
    let t := 1 - (s : ℂ) * ∑ j ∈ Finset.range d, (starRingEnd ℂ) (h j) * z j
    have he : z d = h d * t / (1 + (s : ℂ) * lam d) := by
      apply (eq_div_iff (hden d hd)).mpr
      rw [mul_comm]
      exact hsolve d hd
    rw [mul_add, ← sub_sub]
    change t - (s : ℂ) * ((starRingEnd ℂ) (h d) * z d) = t * _
    rw [he]
    field_simp [hden d hd]
    linear_combination -(s : ℂ) * t * hdiag d hd

theorem volterra_divisor_estimate_from_local {ι : Type} (s : Finset ι) (w : ι → ℂ)
    (R : ℝ) (hpos : ∀ i ∈ s, 0 ≤ (w i).re) (hR : ∀ i ∈ s, ‖w i‖ ≤ R)
    (hfactor : ∀ i ∈ s, ‖(1 - (starRingEnd ℂ) (w i)) / (1 + w i)‖ ≤ 1 ∧
      ‖(1 - (starRingEnd ℂ) (w i)) / (1 + w i) -
        (Real.exp (-(2 * (w i).re)) : ℂ)‖ ≤ 6 * (w i).re * ‖w i‖) :
    ‖(∏ i ∈ s, (1 - (starRingEnd ℂ) (w i)) / (1 + w i)) -
      (Real.exp (-(2 * ∑ i ∈ s, (w i).re)) : ℂ)‖ ≤
        (6 * R) * ∑ i ∈ s, (w i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := hpos i (Finset.mem_insert_self ..)
    have hfi := hfactor i (Finset.mem_insert_self ..)
    have hfR := hR i (Finset.mem_insert_self ..)
    have hs := ih (fun j hj => hpos j (Finset.mem_insert_of_mem hj))
      (fun j hj => hR j (Finset.mem_insert_of_mem hj))
      (fun j hj => hfactor j (Finset.mem_insert_of_mem hj))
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
```
