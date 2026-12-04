```lean
open scoped Polynomial

theorem deck_difference_principal {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (g : A →ₐ[k] A) (W : Set A) (h : A)
    (hfix : ∀ a ∈ W, g a = a) (hgen : Algebra.adjoin k (insert h W) = ⊤) :
    Ideal.span (Set.range fun a => g a - a) = Ideal.span {g h - h} := by
  let I := Ideal.span {g h - h}
  let q := Ideal.Quotient.mkₐ k I
  have eqmod (a : A) (ha : a ∈ Algebra.adjoin k (insert h W)) : q (g a) = q a := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
      · rw [hfix a ha]
    | algebraMap c => rw [g.commutes]
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | mul a b _ _ ha hb => simp only [map_mul, ha, hb]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨a, rfl⟩
    exact Ideal.Quotient.eq.mp (eqmod a (by rw [hgen]; trivial))
  · rintro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact Ideal.subset_span ⟨h, rfl⟩

#check IsPrimitiveRoot.pow_eq_one_iff_dvd
#check IsPrimitiveRoot.pow_eq_one
#check Polynomial.coeff_comp
#check Polynomial.coeff_comp_X_mul
#check Polynomial.coeff_comp_C_mul_X
#check Polynomial.eval₂_at_apply
#check Polynomial.induction_on'
#check Polynomial.isUnit_iff
#check Polynomial.X_dvd_iff
#check Polynomial.sum_monomial_eq
#check Polynomial.as_sum_range_C_mul_X_pow
#check Complex.isPrimitiveRoot_exp
#check IsAlgClosed.exists_primitiveRoot
```
