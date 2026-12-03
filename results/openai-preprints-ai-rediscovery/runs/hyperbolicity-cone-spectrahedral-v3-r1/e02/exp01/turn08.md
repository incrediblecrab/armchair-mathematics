```lean
noncomputable def splitLift {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) : MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some p +
    MvPolynomial.C (m : ℝ)⁻¹ * (MvPolynomial.X none - MvPolynomial.X (some i)) *
      MvPolynomial.rename some (MvPolynomial.pderiv i p)

theorem splitLift_diag {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) :
    MvPolynomial.rename (fun o : Option ι => o.elim i id) (splitLift i m p) = p := by
  simp [splitLift, MvPolynomial.rename_rename, Function.comp_def]
  exact MvPolynomial.rename_id_apply p

theorem splitLift_expansion {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) :
    splitLift i m p = ∑ s ∈ p.support, splitLift i m (MvPolynomial.monomial s (p.coeff s)) := by
  conv_lhs => rw [p.as_sum]
  simp only [splitLift, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

open MvPolynomial in
theorem splitLift_monomial {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (s : ι →₀ ℕ) (a : ℝ) :
    let c := (m : ℝ)⁻¹ * (a * (s i : ℝ))
    splitLift i m (monomial s a) =
      monomial (s.mapDomain some) (a - c) +
      monomial (Finsupp.single none 1 + (s - Finsupp.single i 1).mapDomain some) c := by
  dsimp only
  simp only [splitLift, pderiv_monomial, rename_monomial, mul_assoc, sub_mul, X,
    monomial_mul, one_mul, mul_sub, C_mul_monomial]
  by_cases hk : s i = 0
  · simp [hk]
  have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (by omega)
  have he : Finsupp.single (some i) 1 + (s - Finsupp.single i 1).mapDomain some =
      s.mapDomain some := by
    calc
      _ = (Finsupp.single i 1 + (s - Finsupp.single i 1)).mapDomain some := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      _ = _ := by rw [add_tsub_cancel_of_le hle]
  rw [he, map_sub]
  abel

def splitBudget {ι : Type} [DecidableEq ι] (i : ι) (d : ι → ℕ) : Option ι → ℕ
  | none => 1
  | some j => if j = i then d i - 1 else d j

theorem split_monomial_degree {σ : Type} (s : σ →₀ ℕ) (a : ℝ) (j : σ) :
    ((MvPolynomial.monomial s a).degreeOf j) ≤ s j := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro t ht
  have he := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
  simpa only [he]

open MvPolynomial in
theorem splitLift_degree {ι : Type} [DecidableEq ι] (i : ι) (d : ι → ℕ)
    (p : MvPolynomial ι ℝ) (hd : ∀ j, p.degreeOf j ≤ d j) (hi : 0 < d i) (j : Option ι) :
    (splitLift i (d i) p).degreeOf j ≤ splitBudget i d j := by
  classical
  rw [splitLift_expansion]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro s hs
  have h (k : ι) : s k ≤ d k := (le_degreeOf_of_mem_support k hs).trans (hd k)
  rw [splitLift_monomial]
  dsimp only
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · by_cases he : s i = d i
    · have hne : (d i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
      have hz : p.coeff s - (d i : ℝ)⁻¹ * (p.coeff s * (s i : ℝ)) = 0 := by
        rw [he]
        field_simp
      simp [hz]
    · apply (split_monomial_degree _ _ _).trans
      cases j with
      | none => rw [Finsupp.mapDomain_notin_range _ _ (by simp)]; exact Nat.zero_le _
      | some k =>
        rw [Finsupp.mapDomain_apply Option.some_injective]
        by_cases hk : k = i
        · subst k
          simp only [splitBudget, if_pos rfl]
          have := h i
          omega
        · simpa [splitBudget, hk] using h k
  · apply (split_monomial_degree _ _ _).trans
    cases j with
    | none => simp [splitBudget, Finsupp.mapDomain_notin_range _ none (by simp)]
    | some k =>
      simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, if_false, zero_add,
        Finsupp.mapDomain_apply Option.some_injective]
      by_cases hk : k = i
      · subst k
        simpa [splitBudget, Finsupp.tsub_apply] using Nat.sub_le_sub_right (h i) 1
      · simpa [splitBudget, hk, Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hk] using h k

#check Finsupp.degree_single
#check Finsupp.degree_add
#check MvPolynomial.mem_support_iff
#check MvPolynomial.isHomogeneous_zero
#check MvPolynomial.IsHomogeneous
#check MvPolynomial.isWeightedHomogeneous_iff
#check MvPolynomial.coeff_eq_zero_of_notMem_support
```
