```lean
theorem hp_overlap_budget {V Z : Type*} [Fintype V] [Fintype Z]
    (adj : V → V → ℝ) (a : V → Z → ℝ) (M t : ℝ)
    (hs : ∀ x y, adj x y = adj y x) (h0 : ∀ x y, 0 ≤ adj x y)
    (hn : ∑ x, ∑ z, a x z ^ 2 = M)
    (hl : ∀ x z, a x z ≠ 0 →
      ∑ y, (if a y z ≠ 0 then adj x y else 0) ≤ t) :
    ∑ x, ∑ y, adj x y * (∑ z, |a x z * a y z|) ≤ M * t := by
  classical
  let b (x y : V) (z : Z) := if a x z ≠ 0 ∧ a y z ≠ 0 then adj x y else 0
  have hm (x y : V) (z : Z) :
      2 * (adj x y * |a x z * a y z|) ≤
        b x y z * a x z ^ 2 + b y x z * a y z ^ 2 := by
    by_cases hx : a x z = 0
    · simp [b, hx]
    by_cases hy : a y z = 0
    · simp [b, hy]
    simp only [b, if_pos (And.intro hx hy), if_pos (And.intro hy hx), ← hs x y, abs_mul]
    have hsq : 2 * (|a x z| * |a y z|) ≤ a x z ^ 2 + a y z ^ 2 := by
      nlinarith [sq_nonneg (|a x z| - |a y z|), sq_abs (a x z), sq_abs (a y z)]
    linarith only [mul_le_mul_of_nonneg_left hsq (h0 x y)]
  have row (x : V) (z : Z) : ∑ y, b x y z * a x z ^ 2 ≤ a x z ^ 2 * t := by
    by_cases hx : a x z = 0
    · simp [hx]
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa [b, hx] using hl x z hx) (sq_nonneg _)
  have bound : ∑ x, ∑ y, ∑ z, b x y z * a x z ^ 2 ≤ M * t := by
    rw [← hn, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => row x z
  have both := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun x _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun y _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset Z)) fun z _ => hm x y z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at both
  have swap : (∑ x, ∑ y, ∑ z, b y x z * a y z ^ 2) =
      ∑ x, ∑ y, ∑ z, b x y z * a x z ^ 2 := Finset.sum_comm
  rw [swap] at both
  linarith

theorem hp_survival_linear (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 - (k : ℝ) * u ≤ (1-u)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu'),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg u)]

#check Fintype.card_pi
#check Fintype.card_congr
#check Fintype.card_subtype_compl
#check Fintype.card_unique
#check SimpleGraph.degree
#check Fintype.card_prod
```
