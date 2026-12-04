```lean
section MixedShiftChains

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem mixed_chain_polynomial_apply
    (A : E →L[ℂ] E) (p : Polynomial ℂ) (e : ℕ → E) (w : ℕ → ℂ)
    (hstep : ∀ j < p.natDegree, A (e j) = w j • e (j + 1)) :
    (Polynomial.aeval A p) (e 0) =
      ∑ j ∈ Finset.range (p.natDegree + 1),
        (p.coeff j * ∏ t ∈ Finset.range j, w t) • e j := by
  have hpowers (j : ℕ) (hj : j ≤ p.natDegree) :
      (A ^ j) (e 0) = (∏ t ∈ Finset.range j, w t) • e j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' A j, ContinuousLinearMap.mul_apply, ih (by omega),
        map_smul, hstep j (by omega), smul_smul, Finset.prod_range_succ]
  rw [Polynomial.aeval_eq_sum_range, ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  change p.coeff j • ((A ^ j) (e 0)) = _
  rw [hpowers j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj), smul_smul]

theorem mixed_chain_polynomial_entry
    (A : E →L[ℂ] E) (p : Polynomial ℂ) (e : ℕ → E) (w : ℕ → ℂ)
    (hstep : ∀ j < p.natDegree, A (e j) = w j • e (j + 1))
    (f : E →L[ℂ] ℂ) (k : ℕ) (hk : k ≤ p.natDegree)
    (hf : ∀ j ≤ p.natDegree, f (e j) = if j = k then 1 else 0) :
    f ((Polynomial.aeval A p) (e 0)) = p.coeff k * ∏ t ∈ Finset.range k, w t := by
  rw [mixed_chain_polynomial_apply A p e w hstep, map_sum, Finset.sum_eq_single k]
  · simp [hf k hk]
  · intro j hj hjk
    have hj' : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [hf j hj', hjk]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

theorem mixed_disjoint_chain_separation
    (A : E →L[ℂ] E) (p : Polynomial ℂ) (e : ℕ → ℕ → E) (w : ℕ → ℕ → ℂ)
    (hstep : ∀ b j, j < p.natDegree → A (e b j) = w b j • e b (j + 1))
    (f : ℕ → E →L[ℂ] ℂ) (k : ℕ) (hk : k ≤ p.natDegree)
    (hf : ∀ a b j, j ≤ p.natDegree →
      f a (e b j) = if a = b ∧ j = k then 1 else 0)
    (hunit : ∀ a, ‖f a‖ ≤ 1) (a b : ℕ) (hab : a ≠ b) :
    ‖p.coeff k * ∏ t ∈ Finset.range k, w a t‖ ≤
      ‖(Polynomial.aeval A p) (e a 0) - (Polynomial.aeval A p) (e b 0)‖ := by
  have haa := mixed_chain_polynomial_entry A p (e a) (w a) (hstep a) (f a) k hk
    (fun j hj => by simpa using hf a a j hj)
  have hab0 : f a ((Polynomial.aeval A p) (e b 0)) = 0 := by
    rw [mixed_chain_polynomial_apply A p (e b) (w b) (hstep b), map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [hf a b j hj', hab]
  let z := (Polynomial.aeval A p) (e a 0) - (Polynomial.aeval A p) (e b 0)
  have hz : f a z = p.coeff k * ∏ t ∈ Finset.range k, w a t := by
    change f a (_ - _) = _
    rw [map_sub, haa, hab0, sub_zero]
  rw [← hz]
  exact ((f a).le_opNorm z).trans (by simpa using
    mul_le_mul_of_nonneg_right (hunit a) (norm_nonneg z))

end MixedShiftChains
```
