```lean
theorem borchardt_row_left_inverse {n : ℕ} (u : Fin n → ℚ)
    (hu : Function.Injective u) (h0 : ∀ j, u j ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℚ, ∀ j k,
      (∑ m : Fin n, B j m * ((-u k) ^ (m : ℕ) * u k)) =
        if j = k then 1 else 0 := by
  classical
  let v : Fin n → ℚ := fun k => -u k
  have hv : Function.Injective v := fun _ _ h => hu (neg_injective h)
  have hd : (Matrix.vandermonde v).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hij : i < j := by simpa using hj
    exact sub_ne_zero.mpr (fun h => (ne_of_gt hij) (hv h))
  let A := (Matrix.vandermonde v).transpose * Matrix.diagonal u
  have hA : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    dsimp only [A]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    exact mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun k _ => h0 k)
  have hEntry (m k : Fin n) : A m k = (-u k) ^ (m : ℕ) * u k := by
    simp [A, Matrix.mul_diagonal, Matrix.vandermonde, v]
  refine ⟨A⁻¹, fun j k => ?_⟩
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M j k)
    (Matrix.nonsing_inv_mul A hA)
  simpa only [Matrix.mul_apply, hEntry, Matrix.one_apply] using h

theorem borchardt_perm_indicator {n : ℕ} (c : Fin n → Fin n) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, (if c i = σ i then (1 : ℚ) else 0)) =
      if Function.Bijective c then 1 else 0 := by
  classical
  have vanishes (σ : Equiv.Perm (Fin n)) (h : ¬ ∀ i, c i = σ i) :
      (∏ i, (if c i = σ i then (1 : ℚ) else 0)) = 0 := by
    obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  by_cases hc : Function.Bijective c
  · rw [if_pos hc]
    let τ := Equiv.ofBijective c hc
    rw [Finset.sum_eq_single τ]
    · simp [τ]
    · intro σ _ hστ
      exact vanishes σ fun h => hστ (Equiv.ext fun i => (h i).symm)
    · simp
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun σ _ => vanishes σ fun h => hc ?_
    have heq : c = ⇑σ := funext h
    rw [heq]
    exact σ.bijective
```
