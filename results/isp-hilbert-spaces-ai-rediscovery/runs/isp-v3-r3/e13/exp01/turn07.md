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
      exact Finset.prod_le_one (fun j _ => norm_nonneg _) hgs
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

#check Complex.sq_norm
#check Complex.normSq_apply
#check Complex.norm_real
#check Complex.normSq_conj
#check Complex.abs_re_le_norm
#check Complex.ofReal_mul
#check Complex.add_conj
#check Complex.normSq_add
#check Complex.normSq_sub
#check Real.exp_sum
```
