```lean
#check Polynomial.natDegree_prod_le
#check Polynomial.natDegree_pow_le
#check MvPolynomial.rename_monomial
#check MvPolynomial.rename_id_apply
#check MvPolynomial.pderiv_monomial
#check MvPolynomial.X_mul_monomial
#check MvPolynomial.monomial_mul_X
#check MvPolynomial.C_mul_monomial
#check MvPolynomial.monomial_mul
#check MvPolynomial.monomial_add
#check MvPolynomial.monomial_zero
#check MvPolynomial.support_monomial_subset
#check MvPolynomial.degreeOf_monomial_le
#check MvPolynomial.degreeOf_add_le
#check MvPolynomial.degreeOf_sum_le
#check MvPolynomial.isHomogeneous_iff
#check MvPolynomial.isHomogeneous_monomial
#check MvPolynomial.IsHomogeneous.sum
#check MvPolynomial.IsHomogeneous.add
#check MvPolynomial.IsHomogeneous.mul
#check MvPolynomial.isHomogeneous_X
#check Finsupp.mapDomain_apply
#check Finsupp.mapDomain_apply_of_injective
#check Finsupp.mapDomain_notin_range
#check Finsupp.mapDomain_sub
#check Finsupp.mapDomain_single
#check Finsupp.mapDomain_add
#check Finsupp.embDomain_apply
#check Finsupp.embDomain_notin_range
#check Finsupp.embDomain_eq_mapDomain
#check Finsupp.sub_apply
#check Finsupp.sum_mapDomain_index
#check Finsupp.sum_embDomain
#check Fintype.sum_option
#check Finset.sum_lt_sum
#check MvPolynomial.rename_id

noncomputable def splitSlice {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ) :
    MvPolynomial ι ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
    (fun j => if j = i then Polynomial.X else Polynomial.C (v j))

theorem splitSlice_degree {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) : (splitSlice i v p).natDegree ≤ p.degreeOf i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  change (MvPolynomial.eval₂ _ _ _).natDegree ≤ _
  rw [MvPolynomial.eval₂_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [RingHom.comp_apply, Polynomial.natDegree_C, zero_add, Finsupp.prod]
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ j ∈ s.support, if j = i then s i else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, ← Polynomial.C_pow]
    _ ≤ s i := by simp
    _ ≤ _ := MvPolynomial.le_degreeOf_of_mem_support i hs

example (l : List ℂ) (z : ℂ) :
    (l.map (fun b => (z - b)⁻¹)).sum = ∑ i, (z - l.get i)⁻¹ := by
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn, List.sum_ofFn]
```

