```lean
open MeasureTheory

theorem tent_comparable_pair_expansion (S : Finset ℕ) (u : ℕ → ℝ)
    (hfar : ∀ m n, 4 * m ≤ n → u m * u n = 0) :
    (∑ n ∈ S, u n) ^ 2 = (∑ n ∈ S, u n ^ 2) +
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n => n ≠ m ∧ n < 4*m ∧ m < 4*n), u m * u n := by
  classical
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : (∑ n ∈ S, if n = m then u m * u n else 0) = u m ^ 2 := by
    simp [hm, pow_two]
  rw [Finset.sum_filter, ← hd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases he : n = m
  · subst n
    simp
  · by_cases hnm : n < 4*m
    · by_cases hmn : m < 4*n
      · simp [he, hnm, hmn]
      · have hz : u m * u n = 0 := (mul_comm _ _).trans (hfar n m (by omega))
        simp [he, hmn, hz]
    · simp [he, hnm, hfar m n (by omega : 4*m ≤ n)]

theorem tent_shell_diagonal_bound (X : ℕ) (u : ℕ → ℝ → ℝ)
    (hu : ∀ n, Continuous (u n))
    (hsize : ∀ n ∈ Finset.range (2*X), ∀ x ∈ Set.Icc (X : ℝ) (2*(X : ℝ)),
      |u n x| ≤ (X : ℝ)) :
    (∫ x in (X : ℝ)..(2*(X : ℝ)), ∑ n ∈ Finset.range (2*X), (u n x)^2) ≤
      2*(X : ℝ)^4 := by
  let S := Finset.range (2*X)
  let f (x : ℝ) := ∑ n ∈ S, (u n x)^2
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hp : (X : ℝ) ≤ 2*(X : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) X]
  have hb (x : ℝ) (hx : x ∈ Set.Icc (X : ℝ) (2*(X : ℝ))) :
      f x ≤ 2*(X : ℝ)^3 := by
    calc
      _ ≤ ∑ _n ∈ S, (X : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro n hn
        simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg (u n x)) (hsize n hn x hx) 2
      _ = _ := by simp [S] <;> ring
  calc
    (∫ x in (X : ℝ)..(2*(X : ℝ)), f x) ≤
        ∫ _x in (X : ℝ)..(2*(X : ℝ)), 2*(X : ℝ)^3 :=
      intervalIntegral.integral_mono_on hp (hf.intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..) hb
    _ = _ := by simp [intervalIntegral.integral_const] <;> ring
```
