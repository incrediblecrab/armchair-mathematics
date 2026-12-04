```lean
namespace CosetStar

abbrev Leaf := Fin 3

private theorem rotate_sum (f : Leaf → ℤ) (i : Leaf) :
    (∑ j, f j) = f i + f (i+1) + f (i+2) := by
  have base : (∑ j, f j) = f 0 + f 1 + f 2 := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [base]
  fin_cases i
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    ring
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    ring

private theorem indices : ∀ i : Leaf, (i+1)+1 = i+2 ∧ (i+2)+1 = i := by
  decide

-- a_i goes from leaf i to the hub, b_i back from the hub, and c_i
-- goes from leaf i to leaf i+1. The last surviving cut has two
-- distinct endpoints in every forward leaf-to-leaf block.
theorem last_star_impossible {G : Type} [Group G] [DecidableEq G]
    (a b c : Leaf → G) (oriented : ∀ i, a i * b i ≠ 1)
    (x : Leaf → ℤ) (hx : ∀ i, 0 ≤ x i) (h : ℤ)
    (leaf : ∀ i, x i +
      (if a i * b (i+2) = c i * c (i+1) then x (i+2) else 2 * x (i+2)) < h)
    (hub : h < ∑ i, if b (i+1) = b i * c i then x (i+1) else 0) : False := by
  let w (i : Leaf) := if b (i+1) = b i * c i then x (i+1) else 0
  have hw (i : Leaf) : w i ≤ x (i+1) := by
    dsimp only [w]
    split
    · exact le_rfl
    · exact hx _
  have weak (i : Leaf) : x i + x (i+2) < h := by
    have hl := leaf i
    split at hl
    · exact hl
    · linarith [hx (i+2)]
  have tight (i : Leaf) : b (i+1) = b i * c i := by
    by_contra hn
    have hh : h < ∑ j, w j := hub
    rw [rotate_sum w i, show w i = 0 from if_neg hn, zero_add] at hh
    have h₁ := hw (i+1)
    have h₂ := hw (i+2)
    rw [(indices i).1] at h₁
    rw [(indices i).2] at h₂
    linarith [weak i]
  have collision (i : Leaf) : a i * b (i+2) ≠ c i * c (i+1) := by
    have e : b (i+2) = b i * (c i * c (i+1)) := calc
      _ = b ((i+1)+1) := congrArg b (indices i).1.symm
      _ = b (i+1) * c (i+1) := tight (i+1)
      _ = _ := by rw [tight i, mul_assoc]
    intro he
    rw [e, ← mul_assoc] at he
    apply oriented i
    exact mul_right_cancel (show (a i * b i) * (c i * c (i+1)) =
      1 * (c i * c (i+1)) by simpa only [one_mul] using he)
  have lower (i : Leaf) : x i + 2 * x (i+2) < h := by
    simpa only [if_neg (collision i)] using leaf i
  have upper : h < x 0 + x 1 + x 2 := calc
    h < ∑ i, w i := hub
    _ ≤ ∑ i : Leaf, x (i+1) := Finset.sum_le_sum fun i _ => hw i
    _ = _ := by
      rw [rotate_sum (fun i : Leaf => x (i+1)) 0]
      change x 1 + x 2 + x 0 = x 0 + x 1 + x 2
      ring
  have l₀ : x 0 + 2 * x 2 < h := lower 0
  have l₁ : x 1 + 2 * x 0 < h := lower 1
  have l₂ : x 2 + 2 * x 1 < h := lower 2
  omega

end CosetStar
```
