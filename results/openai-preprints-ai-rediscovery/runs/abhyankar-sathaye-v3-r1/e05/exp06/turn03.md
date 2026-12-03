```lean
open MvPolynomial

section PencilCriterion

variable {R : Type*} [CommRing R] [IsDomain R]

theorem pencil_irred_const {F : R} (hF : Irreducible F) :
    Irreducible (Polynomial.C F) := by
  first
  | exact?
  | refine irreducible_iff.mpr ⟨?_, ?_⟩
    · intro hu
      exact hF.not_isUnit (by simpa using hu.map (Polynomial.evalRingHom (0 : R)))
    · intro p q hpq
      have hn : Polynomial.C F ≠ 0 := by simpa using hF.ne_zero
      have hp : p ≠ 0 := fun h => hn (by rw [hpq, h, zero_mul])
      have hq : q ≠ 0 := fun h => hn (by rw [hpq, h, mul_zero])
      have hd := congrArg Polynomial.natDegree hpq
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp hq] at hd
      have ep := Polynomial.eq_C_of_natDegree_eq_zero (p := p) (by omega)
      have eq := Polynomial.eq_C_of_natDegree_eq_zero (p := q) (by omega)
      rw [ep, eq, ← map_mul] at hpq
      rcases hF.isUnit_or_isUnit (Polynomial.C_injective hpq) with h | h
      · exact Or.inl (ep ▸ h.map Polynomial.C)
      · exact Or.inr (eq ▸ h.map Polynomial.C)

theorem pencil_graph_forces_translation {F : R} (hF : Irreducible F)
    (σ : Polynomial R ≃+* Polynomial R)
    (hzero : Polynomial.eval 0 (σ (Polynomial.C F)) = F)
    (hgraph : Polynomial.eval F (σ (Polynomial.C F)) = 0) :
    σ (Polynomial.C F) = Polynomial.C F - Polynomial.X := by
  have hi := (MulEquiv.irreducible_iff σ).mpr (pencil_irred_const hF)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hgraph
  have hu := (hi.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C F)
  obtain ⟨a, _, rfl⟩ := Polynomial.isUnit_iff.mp hu
  have he := congrArg (Polynomial.eval 0) hq
  simp only [hzero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub] at he
  have hc : F * (1 + a) = 0 := by linear_combination he
  have ha : a = -1 := by
    have h := (mul_eq_zero.mp hc).resolve_left hF.ne_zero
    linear_combination h
  rw [hq, ha, map_neg, map_one]
  ring

end PencilCriterion

#check Polynomial.ringHom_ext
#check Polynomial.ringHom_ext'
#check Polynomial.algHom_ext
#check Polynomial.CAlgHom
#check Polynomial.evalAlgHom
#check Polynomial.mapAlgHom
#check Polynomial.map_surjective
#check Polynomial.map_eq_zero_iff
#check Polynomial.coeff_map
#check Polynomial.ext_iff
#check Polynomial.eval₂_C
#check Polynomial.eval₂_X
#check Polynomial.algEquivOfAlgEquiv
#check Polynomial.mapEquiv
#check MvPolynomial.finSuccEquiv_X_zero
#check MvPolynomial.finSuccEquiv_X_succ
#check RingEquiv.toAlgEquiv
#check AlgEquiv.ofRingEquiv
#check Ideal.Quotient.lift_mk
#check Ideal.Quotient.lift_mkₐ
```
