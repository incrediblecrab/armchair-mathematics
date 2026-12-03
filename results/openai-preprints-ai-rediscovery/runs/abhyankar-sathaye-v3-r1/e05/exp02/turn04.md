```lean
open scoped Polynomial

private def SubstMod {R : Type*} [CommRing R] (p : R[X]) (k : R) : Prop :=
  (∀ q : R[X], ∃ d : R[X], Polynomial.C k ∣ q - d.comp p) ∧
  (∀ q : R[X], Polynomial.C k ∣ q.comp p → Polynomial.C k ∣ q)

private theorem substMod_mul {R : Type*} [CommRing R] [IsDomain R]
    (p : R[X]) {l m : R} (hl : l ≠ 0)
    (sl : SubstMod p l) (sm : SubstMod p m) : SubstMod p (l * m) := by
  constructor
  · intro q
    obtain ⟨d, t, ht⟩ := sl.1 q
    obtain ⟨b, u, hu⟩ := sm.1 t
    refine ⟨d + Polynomial.C l * b, u, ?_⟩
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, map_mul]
    linear_combination ht + Polynomial.C l * hu
  · intro q h
    rw [map_mul] at h
    obtain ⟨t, ht⟩ := sl.2 q ((dvd_mul_right _ _).trans h)
    obtain ⟨u, hu⟩ := h
    rw [ht, Polynomial.mul_comp, Polynomial.C_comp, mul_assoc] at hu
    have hc : Polynomial.C l ≠ 0 := by simpa using hl
    obtain ⟨b, hb⟩ := sm.2 t ⟨u, mul_left_cancel₀ hc hu⟩
    exact ⟨b, by rw [ht, hb, map_mul, mul_assoc]⟩

#check Polynomial.C_dvd_iff_dvd_coeff
#check Polynomial.C_dvd_iff
#check Polynomial.dvd_iff_isRoot
#check Polynomial.X_sub_C_dvd_iff
#check Polynomial.IsRoot.def
#check Polynomial.evalRingHom
#check Polynomial.coeff_map
#check Polynomial.map_C
#check Polynomial.map_X
#check Polynomial.map_sub
#check Polynomial.comp_sub
#check Polynomial.sub_comp
#check Polynomial.comp_assoc
#check Polynomial.roots_prod_X_sub_C
#check Polynomial.prod_multiset_X_sub_C
#check Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
#check IsAlgClosed.splits
#check Polynomial.Splits.eq_prod_roots
#check Polynomial.Splits.exists_eval_eq_zero
#check Polynomial.exists_root_of_natDegree_pos
#check IsAlgClosed.exists_root
#check Polynomial.natDegree_mul
#check Polynomial.natDegree_X_sub_C
#check Polynomial.eq_C_of_natDegree_eq_zero
#check Polynomial.eval₂RingHom
#check Polynomial.comp_X
#check dvd_sub_comm
#check Polynomial.X_sub_C_ne_zero
```
