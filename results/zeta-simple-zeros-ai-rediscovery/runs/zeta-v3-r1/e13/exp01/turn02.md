```lean
namespace MollifierDiagonal

noncomputable section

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

def twist (p : ℝ) (x y : ℂ) : ℂ :=
  Complex.exp ((Real.log p : ℂ) * (-1 - x - y))

def factor (p : ℝ) (u v α β : ℂ) : ℂ :=
  residual (twist p u β) (twist p v α) (twist p u v)

def gap : ℝ := 1 - (2 : ℝ) ^ (-(7/8 : ℝ))

theorem gap_pos : 0 < gap := by
  unfold gap
  apply sub_pos.mpr
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : Real.log 2 * (-(7/8 : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by norm_num)
  simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr h

theorem twist_norm {p : ℝ} (hp : 1 ≤ p) {x y : ℂ}
    (hx : ‖x‖ ≤ 1/16) (hy : ‖y‖ ≤ 1/16) :
    ‖twist p x y‖ ≤ p ^ (-(7/8 : ℝ)) := by
  have hp₀ : 0 < p := by linarith
  rw [twist, Complex.norm_exp, Real.rpow_def_of_pos hp₀]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.neg_re, Complex.one_re]
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hp)
  linarith [(abs_le.mp ((Complex.abs_re_le_norm x).trans hx)).1,
    (abs_le.mp ((Complex.abs_re_le_norm y).trans hy)).1]

theorem twist_deriv (p : ℝ) (x y : ℂ) :
    HasDerivAt (fun z => twist p x z) (-(Real.log p : ℂ) * twist p x y) y := by
  have h := (Complex.hasDerivAt_exp _).comp y
    (((hasDerivAt_const y (-1 - x)).sub (hasDerivAt_id y)).const_mul (Real.log p : ℂ))
  simpa [twist, Function.comp_def, mul_comm] using h

theorem twist_lipschitz {p : ℝ} (hp : 1 ≤ p) {x y z : ℂ}
    (hx : ‖x‖ ≤ 1/16) (hy : ‖y‖ ≤ 1/16) (hz : ‖z‖ ≤ 1/16) :
    ‖twist p x z - twist p x y‖ ≤
      (Real.log p * p ^ (-(7/8 : ℝ))) * ‖z - y‖ := by
  let D := Metric.closedBall (0 : ℂ) (1/16)
  have memD (w : ℂ) : w ∈ D ↔ ‖w‖ ≤ 1/16 := by
    simp [D, Metric.mem_closedBall]
  have hb (w : ℂ) (hw : w ∈ D) :
      ‖-(Real.log p : ℂ) * twist p x w‖ ≤ Real.log p * p ^ (-(7/8 : ℝ)) := by
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp)] using
      mul_le_mul_of_nonneg_left (twist_norm hp hx ((memD w).mp hw)) (Real.log_nonneg hp)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (twist_deriv p x w).hasDerivWithinAt) hb
    (convex_closedBall _ _) ((memD y).mpr hy) ((memD z).mpr hz)

theorem shift_swap (p : ℝ) (x y : ℂ) : twist p x y = twist p y x := by
  unfold twist
  rw [show -1 - x - y = -1 - y - x by ring]

def majorant (p : ℝ) : ℝ :=
  (Real.log p)^2 * p ^ (-(7/4 : ℝ)) / gap^2

theorem factor_error {p : ℝ} (hp : 2 ≤ p) {u v α β : ℂ}
    (hu : ‖u‖ ≤ 1/16) (hv : ‖v‖ ≤ 1/16)
    (hα : ‖α‖ ≤ 1/16) (hβ : ‖β‖ ≤ 1/16) :
    ‖factor p u v α β - 1‖ ≤ ‖u - α‖ * ‖v - β‖ * majorant p := by
  have hp₁ : 1 ≤ p := by linarith
  have hp₀ : 0 < p := by linarith
  let X := twist p u β
  let Y := twist p v α
  let Z := twist p u v
  let L := Real.log p * p ^ (-(7/8 : ℝ))
  have hL : 0 ≤ L := mul_nonneg (Real.log_nonneg hp₁) (Real.rpow_nonneg hp₀.le _)
  have hZX : ‖Z - X‖ ≤ L * ‖v - β‖ := twist_lipschitz hp₁ hu hβ hv
  have hZY : ‖Z - Y‖ ≤ L * ‖u - α‖ := by
    change ‖twist p u v - twist p v α‖ ≤ _
    rw [shift_swap p u v]
    exact twist_lipschitz hp₁ hv hα hu
  have hbase := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hp
    (by norm_num : -(7/8 : ℝ) ≤ 0)
  have hden (w : ℂ) (hw : ‖w‖ ≤ p ^ (-(7/8 : ℝ))) : gap ≤ ‖1 - w‖ := by
    have ht := norm_add_le (1-w) w
    rw [sub_add_cancel, norm_one] at ht
    dsimp [gap]
    linarith [hw.trans hbase]
  have hX := hden X (twist_norm hp₁ hu hβ)
  have hY := hden Y (twist_norm hp₁ hv hα)
  have hprod := mul_le_mul hZX hZY (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))
  have hsquare := mul_le_mul hX hY gap_pos.le (norm_nonneg _)
  have hpow : p ^ (-(7/8 : ℝ)) * p ^ (-(7/8 : ℝ)) = p ^ (-(7/4 : ℝ)) := by
    rw [← Real.rpow_add hp₀] <;> norm_num
  change ‖residual X Y Z - 1‖ ≤ _
  simp only [residual_sub_one (norm_pos_iff.mp (gap_pos.trans_le hX))
    (norm_pos_iff.mp (gap_pos.trans_le hY)), norm_div, norm_neg, norm_mul]
  calc
    _ ≤ (‖Z-X‖ * ‖Z-Y‖) / (gap * gap) :=
      div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_pos gap_pos gap_pos) hsquare
    _ ≤ ((L * ‖v-β‖) * (L * ‖u-α‖)) / (gap * gap) :=
      div_le_div_of_nonneg_right hprod (mul_nonneg gap_pos.le gap_pos.le)
    _ = _ := by unfold majorant; dsimp [L]; rw [← hpow]; ring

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
    have hprod := mul_le_mul hi' hP (norm_nonneg P) ((norm_nonneg _).trans hi')
    have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (g i)) (Real.exp_pos B).le
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
    change ‖f i * P - 1‖ ≤ Real.exp (g i) * Real.exp B - 1
    calc
      _ = ‖(f i - 1) * P + (P - 1)‖ := by congr 1 <;> ring
      _ ≤ ‖(f i - 1) * P‖ + ‖P - 1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul]; nlinarith only [hprod, hS, hexp]

theorem log_sq_mul_bound {p : ℝ} (hp : 1 ≤ p) :
    (Real.log p)^2 * p ^ (-(7/4 : ℝ)) ≤ 64 * p ^ (-(3/2 : ℝ)) := by
  have hp₀ : 0 < p := by linarith
  have he := Real.add_one_le_exp (Real.log p * (1/8))
  rw [← Real.rpow_def_of_pos hp₀] at he
  have hl : Real.log p ≤ 8 * p ^ (1/8 : ℝ) := by linarith
  have hs := mul_self_le_mul_self (Real.log_nonneg hp) hl
  calc
    _ ≤ ((8 * p ^ (1/8 : ℝ)) * (8 * p ^ (1/8 : ℝ))) * p ^ (-(7/4 : ℝ)) := by
      simpa only [pow_two] using
        mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hp₀.le (-(7/4 : ℝ)))
    _ = 64 * (p ^ (1/8 : ℝ) * p ^ (1/8 : ℝ) * p ^ (-(7/4 : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hp₀, ← Real.rpow_add hp₀] <;> norm_num

theorem majorant_nonneg (n : ℕ) : 0 ≤ majorant n :=
  div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _)

theorem summable_majorant : Summable (fun n : ℕ => majorant n) := by
  have hs : Summable (fun n : ℕ => (64 / gap^2) * (n : ℝ) ^ (-(3/2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).mul_left _
  apply Summable.of_nonneg_of_le majorant_nonneg _ hs
  intro n
  cases n with
  | zero => norm_num [majorant, Real.zero_rpow]
  | succ n =>
    have hp : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ n + 1 by omega)
    calc
      _ ≤ (64 * (((n + 1 : ℕ) : ℝ) ^ (-(3/2 : ℝ)))) / gap^2 :=
        div_le_div_of_nonneg_right (log_sq_mul_bound hp) (sq_nonneg _)
      _ = _ := by ring

theorem cutoff_uniform (S : Finset ℕ) (hS : ∀ n ∈ S, 2 ≤ n) {u v α β : ℂ}
    (hu : ‖u‖ ≤ 1/16) (hv : ‖v‖ ≤ 1/16)
    (hα : ‖α‖ ≤ 1/16) (hβ : ‖β‖ ≤ 1/16) :
    ‖(∏ n ∈ S, factor n u v α β) - 1‖ ≤
      Real.exp ((‖u-α‖ * ‖v-β‖) * ∑' n : ℕ, majorant n) - 1 := by
  let δ := ‖u-α‖ * ‖v-β‖
  have h := finite_product_error S (fun n => factor n u v α β)
    (fun n => δ * majorant n) (fun n hn =>
      factor_error (by exact_mod_cast hS n hn) hu hv hα hβ)
  apply h.trans
  apply sub_le_sub_right _ 1
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (summable_majorant.sum_le_tsum S (fun n _ => majorant_nonneg n))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end
end MollifierDiagonal
```
