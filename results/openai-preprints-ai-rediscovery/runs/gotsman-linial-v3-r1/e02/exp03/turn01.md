```lean
noncomputable def repChar {b : ℕ} (s : Finset (Fin b)) (x : Cube b) : ℝ :=
  ∏ i ∈ s, cubeCoord x i

theorem repCoordFlip {b : ℕ} (i j : Fin b) (x : Cube b) :
    cubeCoord (flipAt i x) j = if j = i then -cubeCoord x j else cubeCoord x j := by
  by_cases h : j = i
  · subst j
    cases hx : x i <;> simp [cubeCoord, flipAt, hx]
  · simp [cubeCoord, flipAt, h]

theorem repChar_flip {b : ℕ} (s : Finset (Fin b)) (i : Fin b) (x : Cube b) :
    repChar s (flipAt i x) = if i ∈ s then -repChar s x else repChar s x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [repChar]
  | @insert a s ha ih =>
    simp only [repChar] at ih ⊢
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, repCoordFlip]
    by_cases h : a = i
    · subst a
      simp [ha]
    · by_cases ht : i ∈ s <;> simp [h, Ne.symm h, ht]

theorem repChar_square {b : ℕ} (s : Finset (Fin b)) (x : Cube b) :
    repChar s x * repChar s x = 1 := by
  classical
  unfold repChar
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases hx : x i <;> simp [cubeCoord, hx]

def repFlipEquiv {b : ℕ} (i : Fin b) : Cube b ≃ Cube b :=
  let inv : Function.Involutive (flipAt i) := by
    intro x
    funext j
    by_cases h : j = i
    · subst j
      simp [flipAt]
    · simp [flipAt, h]
  ⟨flipAt i, flipAt i, inv, inv⟩

theorem repChar_orthog {b : ℕ} (s t : Finset (Fin b)) :
    (∑ x : Cube b, repChar s x * repChar t x) =
      if s = t then (2 : ℝ)^b else 0 := by
  classical
  by_cases h : s = t
  · subst t
    simp [repChar_square, Cube]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ s ↔ i ∈ t) := by
      by_contra! hall
      exact h (Finset.ext hall)
    have hneg (x : Cube b) :
        repChar s (flipAt i x) * repChar t (flipAt i x) = -(repChar s x * repChar t x) := by
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [repChar_flip]
    have he := (repFlipEquiv i).sum_comp (fun x => repChar s x * repChar t x)
    change (∑ x : Cube b, repChar s (flipAt i x) * repChar t (flipAt i x)) = _ at he
    simp only [hneg, Finset.sum_neg_distrib] at he
    linarith

#check MvPolynomial.as_sum
#check MvPolynomial.eval_monomial
#check MvPolynomial.totalDegree
#check MvPolynomial.le_totalDegree
#check Finsupp.prod
#check Finset.card_le_sum
#check Finset.sum_mul_sq_le_sq_mul_sq
#check Finset.sum_fiberwise_eq_sum_filter
```
