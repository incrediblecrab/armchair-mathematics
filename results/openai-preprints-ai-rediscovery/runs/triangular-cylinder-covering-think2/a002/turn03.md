```lean
theorem simplex_mixed_box_reciprocal_cell_convex
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hw₁ : ∑ k, w k ≤ 1) (D : ℝ) (hD : 0 ≤ D) :
    Convex ℝ {z : Space × ((κ → ℝ) × (κ → ℝ)) |
      (∀ k, 0 < z.2.1 k ∧ 0 < z.2.2 k) ∧
      (1 + ∑ k, w k * max ((z.2.1 k)⁻¹ + (z.2.2 k)⁻¹ - 1) 0) * ‖z.1‖ ≤ D} := by
  classical
  let price (p n : κ → ℝ) :=
    1 + ∑ k, w k * max ((p k)⁻¹ + (n k)⁻¹ - 1) 0
  let F (p n : κ → ℝ) (k : κ) := max ((p k)⁻¹ + (n k)⁻¹) 1
  have shift (t : ℝ) : max (t - 1) 0 = max t 1 - 1 := by
    rcases le_total t 1 with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right h] <;> ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left h]
  have decomp (p n : κ → ℝ) :
      price p n = (1 - ∑ k, w k) + ∑ k, w k * F p n k := by
    simp only [price, F, shift, mul_sub, mul_one, Finset.sum_sub_distrib] <;> ring
  have expand (t : ℝ) (p n : κ → ℝ) :
      t^2 * price p n =
        (1 - ∑ k, w k) * t^2 + ∑ k, w k * (t^2 * F p n k) := by
    rw [decomp, mul_add, Finset.mul_sum, mul_comm (t^2) (1 - ∑ k, w k)]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rintro ⟨x, p, n⟩ ⟨hx, hxD⟩ ⟨y, q, m⟩ ⟨hy, hyD⟩ a b ha hb hab
  change price p n * ‖x‖ ≤ D at hxD
  change price q m * ‖y‖ ≤ D at hyD
  let P (k : κ) := a * p k + b * q k
  let N (k : κ) := a * n k + b * m k
  let T := a * ‖x‖ + b * ‖y‖
  change (∀ k, 0 < P k ∧ 0 < N k) ∧ price P N * ‖a • x + b • y‖ ≤ D
  have mixpos (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : 0 < a*s + b*t := by
    by_cases h : a = 0
    · have h' : b = 1 := by linarith
      simpa only [h, h', zero_mul, one_mul, zero_add] using ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hs)
        (mul_nonneg hb ht.le)
  refine ⟨fun k => ⟨mixpos _ _ (hx k).1 (hy k).1,
    mixpos _ _ (hx k).2 (hy k).2⟩, ?_⟩
  have cs (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      T^2 * (a*s + b*t)⁻¹ ≤ a * (‖x‖^2 * s⁻¹) + b * (‖y‖^2 * t⁻¹) := by
    have hp := mixpos s t hs ht
    have E : a * (‖x‖^2 * s⁻¹) + b * (‖y‖^2 * t⁻¹) - T^2 * (a*s+b*t)⁻¹ =
        a*b*(t*‖x‖ - s*‖y‖)^2 / (s*t*(a*s+b*t)) := by
      dsimp only [T]
      field_simp [hs.ne', ht.ne', hp.ne'] <;> ring
    rw [← sub_nonneg, E]
    positivity
  have hsq : T^2 ≤ a * ‖x‖^2 + b * ‖y‖^2 := by
    simpa only [mul_one, hab, inv_one] using cs 1 1 zero_lt_one zero_lt_one
  have hcomp (k : κ) :
      T^2 * F P N k ≤ a * (‖x‖^2 * F p n k) + b * (‖y‖^2 * F q m k) := by
    change T^2 * max ((P k)⁻¹ + (N k)⁻¹) 1 ≤ _
    rcases le_total 1 ((P k)⁻¹ + (N k)⁻¹) with H | H
    · rw [max_eq_left H, mul_add]
      have cx := cs (p k) (q k) (hx k).1 (hy k).1
      have cy := cs (n k) (m k) (hx k).2 (hy k).2
      have vx : (p k)⁻¹ + (n k)⁻¹ ≤ F p n k := le_max_left _ _
      have vy : (q k)⁻¹ + (m k)⁻¹ ≤ F q m k := le_max_left _ _
      dsimp only [P, N]
      nlinarith only [cx, cy,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vx (sq_nonneg ‖x‖)) ha,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vy (sq_nonneg ‖y‖)) hb]
    · rw [max_eq_right H, mul_one]
      have vx : 1 ≤ F p n k := le_max_right _ _
      have vy : 1 ≤ F q m k := le_max_right _ _
      nlinarith only [hsq,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vx (sq_nonneg ‖x‖)) ha,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vy (sq_nonneg ‖y‖)) hb]
  have hsum : (∑ k, w k * (T^2 * F P N k)) ≤
      a * (∑ k, w k * (‖x‖^2 * F p n k)) +
      b * (∑ k, w k * (‖y‖^2 * F q m k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    nlinarith only [mul_le_mul_of_nonneg_left (hcomp k) (hw k)]
  have hquad : T^2 * price P N ≤ D*T := by
    calc
      _ ≤ a * (‖x‖^2 * price p n) + b * (‖y‖^2 * price q m) := by
        rw [expand, expand, expand]
        nlinarith only [hsum, mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hw₁)]
      _ ≤ D*T := by
        dsimp only [T]
        nlinarith only [
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxD (norm_nonneg x)) ha,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyD (norm_nonneg y)) hb]
  have hT : price P N * T ≤ D := by
    by_cases h : T = 0
    · simpa only [h, mul_zero] using hD
    · have ht : 0 < T := lt_of_le_of_ne (by dsimp only [T]; positivity) (Ne.symm h)
      by_contra! hbad
      nlinarith only [hquad, mul_lt_mul_of_pos_right hbad ht]
  have hnorm : ‖a • x + b • y‖ ≤ T := by
    calc
      _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = T := by simp only [T, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  have hprice : 0 ≤ price P N :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (le_max_right _ _))
  exact (mul_le_mul_of_nonneg_left hnorm hprice).trans hT
```
