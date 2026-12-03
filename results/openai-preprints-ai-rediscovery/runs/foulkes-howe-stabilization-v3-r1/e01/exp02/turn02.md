```lean
open scoped Pointwise

private theorem column_power_span {A I : Type*} [CommSemiring A] [Algebra ℂ A]
    (c : I → A) (d : ℕ) :
    (Submodule.span ℂ (Set.range c)) ^ d =
      Submodule.span ℂ (Set.range (fun C : Fin d → I => ∏ h, c (C h))) := by
  classical
  rw [Submodule.span_pow]
  congr 1
  ext x
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, rfl⟩
    choose g hg using fun i => (f i).property
    refine ⟨g, ?_⟩
    simp_rw [hg]
    simp [List.prod_ofFn]
  · rintro ⟨g, rfl⟩
    exact ⟨fun i => ⟨c (g i), Set.mem_range_self (g i)⟩, by simp [List.prod_ofFn]⟩

#check MvPolynomial.esymm
#check MvPolynomial.psum
#check MvPolynomial.psum_eq
#check MvPolynomial.esymm_mul_psum
#check MvPolynomial.psum_toFun
#check Multiset.esymm
#check Multiset.esymm_succ
#check Finset.prod_pow_eq_pow_sum
#check Finset.sum_pow
#check Finset.sum_pow_eq_sum_piAntidiag
#check Finset.sum_biUnion
#check Finset.sum_powerset_apply_card
#check Finset.prod_add
#check Finset.prod_sum
#check Finset.sum_involution
#check Finset.sum_fiberwise
#check Equiv.Perm.ofBijective
#check Equiv.Perm.viaFintypeEmbedding
#check Equiv.Perm.subsetCongr
#check Equiv.Perm.exists_map_finset_eq
#check Equiv.Perm.exists_extends
#check Equiv.Perm.extendDomain_apply_image
#check Finset.equivOfCardEq
#check Equiv.ofInjective
#check Fintype.equivOfCardEq
#check Equiv.sum_comp
#check List.prod_ofFn
#check Finset.sum_mem
#check Submodule.prod_mem_pow
#check Finset.prod_mem_pow
#check Finset.prod_induction_nonempty
#check Finset.prod_induction
```

