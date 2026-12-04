```lean
namespace GroupedOffDiagonal

noncomputable def v (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)^2

theorem v_nonneg (n : ℕ) : 0 ≤ v n := by
  unfold v
  positivity

theorem v_step (n : ℕ) :
    v n ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) := by
  let x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₁ : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hy : 0 < x + 1 := by linarith
  change 1 / x^2 ≤ 2 / x - 2 / (x + 1)
  calc
    _ ≤ 2 / (x * (x + 1)) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hx) (mul_pos hx hy)).mpr
      nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx₁)]
    _ = _ := by field_simp [hx.ne', hy.ne'] <;> ring

theorem v_sum_le_two (s : Finset ℕ) : ∑ j ∈ s, v j ≤ 2 := by
  have h (n : ℕ) :
      ∑ j ∈ Finset.range n, v j ≤ 2 - 2 / ((n : ℝ) + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih, v_step n]
  let n := s.sup id + 1
  have hs : s ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc
    _ ≤ ∑ j ∈ Finset.range n, v j :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => v_nonneg j)
    _ ≤ 2 - 2 / ((n : ℝ) + 1) := h n
    _ ≤ 2 := sub_le_self _ (by positivity)

private theorem half_row (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (g : ℕ → ℕ) (hg : ∀ i j, p i → p j → g i = g j → i = j) :
    (∑ i ∈ s, if p i then v (g i) else 0) ≤ 2 := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ j ∈ (s.filter p).image g, v j := by
      rw [Finset.sum_image]
      intro i hi j hj hij
      exact hg i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hij
    _ ≤ 2 := v_sum_le_two _

noncomputable def K (q r : ℕ) : ℝ :=
  (if q < r then v (r - (q + 1)) else 0) +
  (if r < q then v (q - (r + 1)) else 0)

theorem K_symm (q r : ℕ) : K q r = K r q := add_comm _ _

theorem K_nonneg (q r : ℕ) : 0 ≤ K q r := by
  unfold K
  split_ifs <;> simp_all [v] <;> positivity

theorem row_bound (q : ℕ) (s : Finset ℕ) : ∑ r ∈ s, K q r ≤ 4 := by
  simp only [K, Finset.sum_add_distrib]
  have hr := half_row s (fun r => q < r) (fun r => r - (q + 1))
    (by intros; omega)
  have hl := half_row s (fun r => r < q) (fun r => q - (r + 1))
    (by intros; omega)
  linarith only [hr, hl]

end GroupedOffDiagonal
```
