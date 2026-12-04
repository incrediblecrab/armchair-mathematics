```lean
open MvPolynomial
open scoped Polynomial

theorem coordinate_has_polynomial_motion {n : ℕ} [Nontrivial (Fin n)]
    {F : MvPolynomial (Fin n) ℂ} (h : IsCoordinate n F) :
    ∃ D : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ p, Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ) (D p) = p) ∧
      D F = Polynomial.C F ∧ D ≠ Polynomial.CAlgHom := by
  classical
  obtain ⟨φ, i, rfl⟩ := h
  obtain ⟨k, hk⟩ := exists_ne i
  let R := MvPolynomial (Fin n) ℂ
  let U : R →ₐ[ℂ] R[X] := aeval (fun j =>
    Polynomial.C (φ (MvPolynomial.X j)) + if j = k then Polynomial.X else 0)
  have hU (j : Fin n) : U (MvPolynomial.X j) =
      Polynomial.C (φ (MvPolynomial.X j)) + if j = k then Polynomial.X else 0 :=
    MvPolynomial.aeval_X _ _
  let V := (Polynomial.aeval (0 : R) : R[X] →ₐ[R] R).restrictScalars ℂ
  have hVC (r : R) : V (Polynomial.C r) = r := (Polynomial.aeval (0 : R)).commutes r
  have hVX : V Polynomial.X = 0 := Polynomial.aeval_X _
  have hVU : V.comp U = φ.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    change V (U (MvPolynomial.X j)) = φ (MvPolynomial.X j)
    rw [hU, map_add, hVC]
    split <;> simp [hVX]
  refine ⟨U.comp φ.symm.toAlgHom, ?_, ?_, ?_⟩
  · intro p
    exact (DFunLike.congr_fun hVU (φ.symm p)).trans (φ.apply_symm_apply p)
  · change U (φ.symm (φ (MvPolynomial.X i))) = _
    rw [AlgEquiv.symm_apply_apply, hU, if_neg (Ne.symm hk), add_zero]
  · intro he
    have hh := DFunLike.congr_fun he (φ (MvPolynomial.X k))
    change U (φ.symm (φ (MvPolynomial.X k))) = Polynomial.C (φ (MvPolynomial.X k)) at hh
    rw [AlgEquiv.symm_apply_apply, hU, if_pos rfl] at hh
    exact Polynomial.X_ne_zero (by simpa using hh)

#check Polynomial.natDegree_sub_le
#check Polynomial.natDegree_add_le
#check Polynomial.natDegree_pow
#check Polynomial.eq_C_of_natDegree_eq_zero
#check MvPolynomial.weight
#check MvPolynomial.weightedTotalDegree
#check MvPolynomial.weightedHomogeneousComponent
#check MvPolynomial.as_sum
#check MvPolynomial.eval₂_monomial
#check MvPolynomial.aeval_monomial
```
