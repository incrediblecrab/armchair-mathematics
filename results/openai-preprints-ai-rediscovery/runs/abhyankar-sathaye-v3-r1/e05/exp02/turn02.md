```lean
open scoped Polynomial

private theorem completion_dvd {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : R) (p d : R[X])
    (h : Polynomial.C k ∣ d.comp p - Polynomial.X) (s t : S) :
    f k ∣ t - d.eval₂ f (f k * s + p.eval₂ f t) := by
  let I : Ideal S := Ideal.span {f k}
  let q := Ideal.Quotient.mk I
  have hk : q (f k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨l, hl⟩ := h
  have he := congrArg (Polynomial.eval₂ (q.comp f) (q t)) hl
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_comp, Polynomial.eval₂_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.comp_apply, hk, zero_mul,
    sub_eq_zero] at he
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change q (t - _) = 0
  rw [map_sub, sub_eq_zero, Polynomial.hom_eval₂, map_add, map_mul, hk, zero_mul,
    zero_add, Polynomial.hom_eval₂]
  exact he.symm

#check Polynomial.algHom_ext
#check Polynomial.aeval_X
#check Polynomial.eval₂_sub
#check Polynomial.eval₂_mul
#check Polynomial.aeval_def
#check Polynomial.aeval_tower
#check MvPolynomial.aeval_X
#check Polynomial.X_sub_C_pow_dvd_iff
#check Polynomial.isCoprime_X_sub_C_of_isUnit_sub
#check Ideal.quotientInfRingEquivPiQuotient
#check Ideal.Quotient.factor
#check Polynomial.comp_assoc
#check Polynomial.sub_dvd_eval_sub_eval
#check Polynomial.sub_dvd_comp_sub_comp
#check Polynomial.eval₂RingHom
#check Ideal.Quotient.mk_eq_mk_iff_sub_mem
#check IsNilpotent.isUnit_one_sub
#check IsNilpotent.isUnit_one_add
#check Ideal.Quotient.mk_surjective
```

