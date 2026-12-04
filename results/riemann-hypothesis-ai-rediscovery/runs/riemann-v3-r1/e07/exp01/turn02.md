```lean
open scoped BigOperators

theorem bd_quadratic_decay {u : ℝ} (hu : 1 ≤ u) (k : ℕ) :
    (1 - 1 / u) ^ k ≤ (2 * u) ^ 2 / (2 * u + (k : ℝ)) ^ 2 := by
  have hp : 0 < u := by linarith
  have hb : 0 ≤ 1 - 1 / u := sub_nonneg.mpr ((div_le_one hp).2 hu)
  induction k with
  | zero => simp [hp.ne']
  | succ k ih =>
    have hk := Nat.cast_nonneg (α := ℝ) k
    let A : ℝ := 2 * u + k
    have hA : 0 < A := by dsimp [A]; positivity
    have hB : 0 < A + 1 := by linarith
    have hstep : (1 - 1 / u) * (A + 1)^2 ≤ A^2 := by
      rw [show 1 - 1/u = (u-1)/u by field_simp, div_mul_eq_mul_div, div_le_iff₀ hp]
      dsimp only [A]
      nlinarith only [mul_nonneg hp.le hk, sq_nonneg (k : ℝ), hu, hk]
    rw [pow_succ, Nat.cast_succ, ← add_assoc]
    refine (mul_le_mul_of_nonneg_right ih hb).trans ?_
    change (2*u)^2 / A^2 * (1 - 1/u) ≤ (2*u)^2 / (A+1)^2
    apply (le_div_iff₀ (pow_pos hB 2)).2
    calc
      _ = ((2*u)^2 / A^2) * ((1-1/u) * (A+1)^2) := by ring
      _ ≤ ((2*u)^2 / A^2) * A^2 := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = _ := div_mul_cancel₀ _ (pow_ne_zero _ hA.ne')

theorem bd_dilate_resolvent {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (N : ℕ) :
    (∑ d ∈ Finset.range N, 1 / ((a * ((d : ℝ) + 1))^2 + t^2)) ≤
      (2/a) * (1/t - 1/(a * (N : ℝ) + t)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    let x := a * ((N : ℝ) + 1)
    let y := a * (N : ℝ) + t
    have hy : 0 < y := by dsimp [y]; positivity
    have hz : 0 < x+t := by dsimp [x]; positivity
    have he : x+t = y+a := by dsimp [x,y]; ring
    have hden : 0 < x^2+t^2 := by positivity
    have hstep : 1/(x^2+t^2) ≤ (2/a) * (1/y - 1/(x+t)) := calc
      _ ≤ 2/(y*(x+t)) := by
        apply (div_le_div_iff₀ hden (mul_pos hy hz)).2
        nlinarith only [sq_nonneg (x-t), mul_nonneg ha.le hz.le,
          show y*(x+t) = (x+t)^2 - a*(x+t) by rw [he]; ring]
      _ = _ := by
        rw [he]
        have hya : y+a ≠ 0 := (add_pos hy ha).ne'
        field_simp [ha.ne', hy.ne', hya] <;> ring
    rw [Finset.sum_range_succ, Nat.cast_succ]
    change _ + 1/(x^2+t^2) ≤ (2/a) * (1/t - 1/(x+t))
    change _ ≤ (2/a) * (1/t - 1/y) at ih
    linarith only [ih, hstep]
```
