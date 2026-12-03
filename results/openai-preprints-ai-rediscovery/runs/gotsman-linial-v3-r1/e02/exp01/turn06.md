```lean
noncomputable def aaBandPoly (n : ℕ) (r : ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C ((n : ℝ) - r^2) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, MvPolynomial.X i * MvPolynomial.X j

private def aaGood {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  IsMultilinear p ∧ p.totalDegree ≤ 2

private theorem aaMonoGood {n : ℕ} (m : Fin n →₀ ℕ) (c : ℝ)
    (h : ∀ i, m i ≤ 1) : IsMultilinear (MvPolynomial.monomial m c) := by
  classical
  intro s hs
  by_cases he : m = s
  · subst s
    exact h
  · have hc : MvPolynomial.coeff s (MvPolynomial.monomial m c) ≠ 0 :=
      Finsupp.mem_support_iff.mp hs
    simp [MvPolynomial.coeff_monomial, he, Ne.symm he] at hc

private theorem aaGood_C (n : ℕ) (c : ℝ) :
    aaGood (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) := by
  constructor
  · exact aaMonoGood 0 c (by simp)
  · simp

private theorem aaGood_add {n : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : aaGood p) (hq : aaGood q) : aaGood (p + q) := by
  classical
  constructor
  · intro s hs
    have hsub : (p + q).support ⊆ p.support ∪ q.support := by
      first | exact Finsupp.support_add | exact Finsupp.support_add .. | exact?
    rcases Finset.mem_union.mp (hsub hs) with h | h
    · exact hp.1 s h
    · exact hq.1 s h
  · exact (MvPolynomial.totalDegree_add p q).trans (max_le hp.2 hq.2)

private theorem aaGood_sum {n : ℕ} {A : Type*} (s : Finset A)
    (q : A → MvPolynomial (Fin n) ℝ) (h : ∀ j ∈ s, aaGood (q j)) :
    aaGood (∑ j ∈ s, q j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aaGood_C n 0
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact aaGood_add (h j (by simp)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

private theorem aaGood_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    aaGood (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin n) ℝ) := by
  classical
  constructor
  · have he : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
      simp [MvPolynomial.X, MvPolynomial.monomial_mul]
    rw [he]
    apply aaMonoGood
    intro t
    by_cases hi : i = t
    · subst t
      simp [Finsupp.single_apply, hij, Ne.symm hij]
    · by_cases hj : j = t <;> simp [Finsupp.single_apply, hi, hj]
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    simp

theorem aaBandPoly_admissible (n : ℕ) (r : ℝ) :
    IsMultilinear (aaBandPoly n r) ∧ (aaBandPoly n r).totalDegree ≤ 2 := by
  apply aaGood_add (aaGood_C n _)
  apply aaGood_sum
  intro i _
  apply aaGood_sum
  intro j hj
  exact aaGood_pair i j (Ne.symm (Finset.mem_erase.mp hj).1)

theorem aaBandPoly_threshold {n : ℕ} (r : ℝ) (x : Cube n) :
    polynomialThreshold (aaBandPoly n r) x =
      thresholdSign ((∑ i, cubeCoord x i)^2 - r^2) := by
  classical
  let z := cubeCoord x
  have hz (i : Fin n) : z i * z i = 1 := by
    cases h : x i <;> norm_num [z, cubeCoord, h]
  have hi (i : Fin n) : (∑ j ∈ Finset.univ.erase i, z i * z j) + 1 =
      z i * ∑ j, z j := by
    rw [Finset.mul_sum, ← hz i]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hs : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, z i * z j) + (n : ℝ) =
      (∑ i, z i)^2 := by
    calc
      _ = ∑ i : Fin n, ((∑ j ∈ Finset.univ.erase i, z i * z j) + 1) := by
        simp [Finset.sum_add_distrib]
      _ = ∑ i : Fin n, z i * ∑ j, z j := Finset.sum_congr rfl (fun i _ => hi i)
      _ = _ := by rw [← Finset.sum_mul, pow_two]
  unfold polynomialThreshold polynomialValue
  apply congrArg thresholdSign
  simp only [aaBandPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  dsimp only [z] at hs
  linarith
```
