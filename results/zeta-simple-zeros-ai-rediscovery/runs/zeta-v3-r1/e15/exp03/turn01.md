```lean
namespace MellinWeights

private theorem reciprocal_step (a y : ℝ) (ha : 1/8 ≤ a) (n : ℕ) :
    1 / (((n : ℝ) + a)^2 + y^2) + 130 / (1 + |y| + n + 1) ≤
      130 / (1 + |y| + n) := by
  let u := (n : ℝ) + a
  let v := 1 + |y| + (n : ℝ)
  let d := u^2 + y^2
  change 1/d + 130/(v+1) ≤ 130/v
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hu : 0 < u := by dsimp [u]; linarith
  have hv₁ : 1 ≤ v := by dsimp [v]; linarith [abs_nonneg y]
  have hv : 0 < v := by linarith
  have hv' : 0 < v+1 := by linarith
  have hd : 0 < d := add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg y)
  have hlin : v ≤ 8*u + |y| := by dsimp [v, u]; linarith
  have hprod : v*(v+1) ≤ 130*d := by
    have h₁ := mul_le_mul_of_nonneg_left (show v+1 ≤ 2*v by linarith) hv.le
    have h₂ := mul_self_le_mul_self hv.le hlin
    dsimp [d]
    nlinarith only [h₁, h₂, sq_nonneg (u-8*|y|), sq_abs y]
  have hdiv : 1/d ≤ 130/(v*(v+1)) :=
    (div_le_div_iff₀ hd (mul_pos hv hv')).mpr (by simpa using hprod)
  calc
    _ ≤ 130/(v*(v+1)) + 130/(v+1) := add_le_add_right hdiv _
    _ = _ := by field_simp [hv.ne', hv'.ne'] <;> ring

theorem reciprocal_series (a y : ℝ) (ha : 1/8 ≤ a) :
    Summable (fun n : ℕ => 1 / (((n : ℝ) + a)^2 + y^2)) ∧
    (∑' n : ℕ, 1 / (((n : ℝ) + a)^2 + y^2)) ≤ 130 / (1 + |y|) := by
  let f := fun n : ℕ => 1 / (((n : ℝ) + a)^2 + y^2)
  have ht (N : ℕ) :
      (∑ n ∈ Finset.range N, f n) + 130/(1+|y|+N) ≤ 130/(1+|y|) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hs := reciprocal_step a y ha N
      change f N + 130/(1+|y|+N+1) ≤ _ at hs
      rw [← add_assoc (1+|y|) (N : ℝ) 1]
      linarith only [ih, hs]
  have hb (N : ℕ) : (∑ n ∈ Finset.range N, f n) ≤ 130/(1+|y|) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (130 : ℝ)/(1+|y|+N))).trans (ht N)
  have hn (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hs : Summable f := by
    first | exact summable_of_sum_range_le hn hb | exact?
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hb)⟩

end MellinWeights
```
