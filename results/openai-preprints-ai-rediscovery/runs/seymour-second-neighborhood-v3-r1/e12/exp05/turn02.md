```lean
namespace MaskBudget

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cut_price (Q N B L : I → I → ℚ) (i d : I) (cost : ℚ)
    (inv : ∀ a k, (∑ b, Q a b * B b k) = if a = k then 1 else 0)
    (hB : ∀ a k, 0 ≤ B a k) (hL : ∀ a b, 0 ≤ L a b)
    (changeRow : ∀ (x : I → ℚ) (a : I),
      (∑ b, N a b * x b) = (∑ b, Q a b * x b) + (∑ b, L a b * x b) -
        (if a = i then cost * x d else 0))
    (w : I → ℚ) (hw : ∀ b, 0 < w b) (hg : ∀ a, 0 < ∑ b, Q a b * w b)
    (fail : ¬ ∃ x : I → ℚ, (∀ b, 0 < x b) ∧ ∀ a, 0 < ∑ b, N a b * x b)
    (k : I) :
    (if i = k then (1 : ℚ) else 0) + (∑ b, L i b * B b k) ≤ cost * B d k := by
  by_contra! h
  let v (b : I) := B b k
  let f (x : I → ℚ) (a : I) := ∑ b, N a b * x b
  have iv (a : I) : (∑ b, Q a b * v b) = if a = k then 1 else 0 := inv a k
  have hi : 0 < f v i := by
    change 0 < ∑ b, N i b * v b
    rw [changeRow, iv, if_pos rfl]
    exact sub_pos.mpr h
  let t := (|f w i| + 1) / f v i
  have ht : 0 ≤ t := div_nonneg (by positivity) hi.le
  have ht' : t * f v i = |f w i| + 1 := div_mul_cancel₀ _ hi.ne'
  let x (b : I) := w b + t * v b
  have fx (a : I) : f x a = f w a + t * f v a := by
    dsimp only [f, x]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  apply fail
  refine ⟨x, fun b => add_pos_of_pos_of_nonneg (hw b) (mul_nonneg ht (hB b k)), ?_⟩
  intro a
  change 0 < f x a
  rw [fx]
  by_cases ha : a = i
  · subst a
    rw [ht']
    linarith only [neg_le_abs (f w i)]
  · have hv : 0 ≤ f v a := by
      change 0 ≤ ∑ b, N a b * v b
      rw [changeRow, iv, if_neg ha, sub_zero]
      exact add_nonneg (by split <;> norm_num)
        (Finset.sum_nonneg fun b _ => mul_nonneg (hL a b) (hB b k))
    have hwa : 0 < f w a := by
      change 0 < ∑ b, N a b * w b
      rw [changeRow, if_neg ha, sub_zero]
      exact add_pos_of_pos_of_nonneg (hg a)
        (Finset.sum_nonneg fun b _ => mul_nonneg (hL a b) (hw b).le)
    exact add_pos_of_pos_of_nonneg hwa (mul_nonneg ht hv)

theorem aggregate (n : I → I → ℕ) (L : I → I → I → ℕ) (B : I → I → ℚ)
    (hB : ∀ b k, 0 ≤ B b k)
    (price : ∀ a b, 0 < n a b → ∀ k,
      (if a = k then (1 : ℚ) else 0) + (∑ l, (L a b l : ℚ) * B l k) ≤
        2 * (n a b : ℚ) * B b k)
    (i d : I) (hid : 0 < n i d) :
    2 * (if i = d then (1 : ℚ) else 0) + (∑ l, (L i d l : ℚ) / (n d l : ℚ)) ≤
      4 * (n i d : ℚ) * B d d := by
  have one (l : I) (hl : 0 < n d l) : 1 ≤ 2 * (n d l : ℚ) * B l d := by
    have hh := price d l hl d
    rw [if_pos rfl] at hh
    have hn : 0 ≤ ∑ t, (L d l t : ℚ) * B t d :=
      Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (hB t d)
    linarith only [hh, hn]
  have term (l : I) : (L i d l : ℚ) / (n d l : ℚ) ≤ 2 * ((L i d l : ℚ) * B l d) := by
    by_cases hz : n d l = 0
    · simp only [hz, Nat.cast_zero, div_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hB l d))
    · have hp : 0 < n d l := Nat.pos_of_ne_zero hz
      apply (div_le_iff₀ (show (0 : ℚ) < n d l by exact_mod_cast hp)).mpr
      calc
        (L i d l : ℚ) = (L i d l : ℚ) * 1 := (mul_one _).symm
        _ ≤ (L i d l : ℚ) * (2 * (n d l : ℚ) * B l d) :=
          mul_le_mul_of_nonneg_left (one l hp) (Nat.cast_nonneg _)
        _ = _ := by ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => term l)
  rw [← Finset.mul_sum] at hs
  linarith only [hs, price i d hid d]

end MaskBudget
```
