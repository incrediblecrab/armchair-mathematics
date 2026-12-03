```lean
private noncomputable def padSlot (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    (v : Fin n → E) (i : Fin n) : E →ₗ[ℂ] SymPow n E := by
  classical
  let c := ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, SymmetricAlgebra.ι ℂ E (v j)
  have he (y : E) :
      (symMonomial n E (Function.update v i y)).val = SymmetricAlgebra.ι ℂ E y * c := by
    change (∏ j, SymmetricAlgebra.ι ℂ E (Function.update v i y j)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  exact {
    toFun := fun y => symMonomial n E (Function.update v i y)
    map_add' := by intro x y; apply Subtype.ext; simp [he, add_mul]
    map_smul' := by intro r x; apply Subtype.ext; simp [he, smul_mul_assoc]
  }

private theorem pad_one_replacement {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (U : Submodule ℂ F) (L : E →ₗ[ℂ] F)
    (s : Set E) {v : E} (hv : v ∈ Submodule.span ℂ s) (hbad : L v ∉ U) :
    ∃ w ∈ s, L w ∉ U := by
  by_contra! h
  exact hbad ((Submodule.span_le.mpr (p := U.comap L) h) hv)

#check Matrix.vandermonde
#check Matrix.det_vandermonde
#check Matrix.linearIndependent_rows_of_det_ne_zero
#check Matrix.linearIndependent_rows_iff_isUnit
#check LinearIndependent.span_eq_top_of_card_eq_finrank
#check Submodule.span_induction
#check Submodule.map_subtype_span
#check Finset.exists_subset_card_eq
#check Finset.card_biUnion_le
#check Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
#check Finset.prod_bij
#check Finset.prod_erase_mul
#check Equiv.ofBijective
#check Fintype.equivOfCardEq
#check Finset.card_compl
#check Finset.card_sdiff_of_subset
#check Multiset.prod_map_erase
```

