```lean
namespace MollifierDiagonal

def residual (X Y Z : ℂ) : ℂ :=
  (1 - Z) * (1 - X - Y + Z) / ((1 - X) * (1 - Y))

theorem four_valuations {W : ℂ} (hW : ‖W‖ < 1) (X Y Z : ℂ) :
    HasSum (fun j : ℕ => W^j - X * W^j - Y * W^j + Z * W^j)
      ((1 - X - Y + Z) / (1 - W)) := by
  have h := hasSum_geometric_of_norm_lt_one hW
  simpa only [div_eq_mul_inv, add_mul, sub_mul, one_mul] using
    (((h.sub (h.mul_left X)).sub (h.mul_left Y)).add (h.mul_left Z))

theorem extract_local {W X Y Z : ℂ} (hW : 1 - W ≠ 0) (hX : 1 - X ≠ 0)
    (hY : 1 - Y ≠ 0) (hZ : 1 - Z ≠ 0) :
    (1 - X - Y + Z) / (1 - W) =
      ((1 - X) * (1 - Y) / ((1 - W) * (1 - Z))) * residual X Y Z := by
  unfold residual
  field_simp [hW, hX, hY, hZ] <;> ring

theorem residual_sub_one {X Y Z : ℂ} (hX : 1 - X ≠ 0) (hY : 1 - Y ≠ 0) :
    residual X Y Z - 1 = -((Z - X) * (Z - Y)) / ((1 - X) * (1 - Y)) := by
  unfold residual
  field_simp [hX, hY] <;> ring

theorem finite_product_error {ι : Type*} (S : Finset ι) (f : ι → ℂ) (g : ι → ℝ)
    (hg : ∀ i ∈ S, ‖f i - 1‖ ≤ g i) :
    ‖(∏ i ∈ S, f i) - 1‖ ≤ Real.exp (∑ i ∈ S, g i) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hS := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hi' := hg i (Finset.mem_insert_self i S)
    let P := ∏ j ∈ S, f j
    let B := ∑ j ∈ S, g j
    change ‖P - 1‖ ≤ Real.exp B - 1 at hS
    have hP : ‖P‖ ≤ Real.exp B := by
      have ht := norm_add_le (P - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one] at ht
      linarith
    have hgi := (norm_nonneg _).trans hi'
    have hprod := mul_le_mul hi' hP (norm_nonneg P) hgi
    have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (g i)) (Real.exp_pos B).le
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
    change ‖f i * P - 1‖ ≤ Real.exp (g i) * Real.exp B - 1
    calc
      _ = ‖(f i - 1) * P + (P - 1)‖ := by congr 1 <;> ring
      _ ≤ ‖(f i - 1) * P‖ + ‖P - 1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul]; nlinarith only [hprod, hS, hexp]

end MollifierDiagonal

#check Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
#check Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
#check convex_closedBall
#check Complex.hasDerivAt_exp
#check Complex.norm_exp
#check Complex.abs_re_le_norm
#check Real.rpow_def_of_pos
#check Real.rpow_le_rpow_of_nonpos
#check Real.summable_nat_rpow
```
