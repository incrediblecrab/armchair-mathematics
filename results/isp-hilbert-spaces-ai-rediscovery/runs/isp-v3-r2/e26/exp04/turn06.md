```lean
open scoped BigOperators

theorem tag_digit_gram (a b e x y : ℝ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    let d := (2 + a*b)/3
    let f := (a-b)/3
    let B := f^2 + 1/9
    let A := d^2 + B
    let u := d*x + f*y
    let v := f*x - y/3
    let w := -x/3
    let U := e*y/3
    let V := e*(x/3 + f*y)
    let W := e*(f*x - d*y)
    u^2 + v^2 + w^2 = A*x^2 + B*y^2 ∧
    U^2 + V^2 + W^2 = e^2*(B*x^2 + A*y^2) ∧
    u*U + v*V + w*W = (5/9)*e*x*y := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    dsimp only <;> refine ⟨?_, ?_, ?_⟩ <;> ring

theorem tag_word_gram_bounds (a b e p q : ℕ → ℝ)
    (h₀ : p 0 = 1 ∧ q 0 = 0) (hq : ∀ j, 0 ≤ q j)
    (hb : ∀ j, 0 ≤ b j) (hba : ∀ j, b j ≤ a j) (he : ∀ j, e j ^ 2 ≤ 1)
    (hs : ∀ j, p (j+1) = a j*p j + b j*q j ∧
      q (j+1) = e j^2*(b j*p j + a j*q j)) (s : ℕ) :
    (∏ j ∈ Finset.range s, a j) ≤ p s ∧
    p s + q s ≤ ∏ j ∈ Finset.range s, (a j + b j*e j^2) := by
  induction s with
  | zero => simp [h₀.1, h₀.2]
  | succ n ih =>
    have ha := (hb n).trans (hba n)
    have hd : b n + a n*e n^2 ≤ a n + b n*e n^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hba n)) (sub_nonneg.mpr (he n))]
    constructor
    · rw [Finset.prod_range_succ, (hs n).1]
      exact (mul_le_mul_of_nonneg_right ih.1 ha).trans
        (by nlinarith [mul_nonneg (hb n) (hq n)])
    · rw [Finset.prod_range_succ]
      calc
        p (n+1) + q (n+1) =
            p n*(a n + b n*e n^2) + q n*(b n + a n*e n^2) := by
              rw [(hs n).1, (hs n).2]; ring
        _ ≤ p n*(a n + b n*e n^2) + q n*(a n + b n*e n^2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (hq n))
        _ = (p n + q n)*(a n + b n*e n^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih.2
          (add_nonneg ha (mul_nonneg (hb n) (sq_nonneg _)))
```
