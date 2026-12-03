```lean
abbrev CalRing := MvPolynomial (Fin 3) ℂ

noncomputable def calW (m : ℕ) : CalRing :=
  MvPolynomial.X 2 + MvPolynomial.X 0 ^ m

noncomputable def calV (m : ℕ) : CalRing :=
  MvPolynomial.X 1 + calW m ^ m

noncomputable def calF (m : ℕ) : CalRing :=
  MvPolynomial.X 0 + calV m ^ m

noncomputable def calTo (m : ℕ) : CalRing →ₐ[ℂ] CalRing :=
  MvPolynomial.aeval ![calW m, calV m, calF m]

noncomputable def calFrom (m : ℕ) : CalRing →ₐ[ℂ] CalRing :=
  let x : CalRing := MvPolynomial.X 2 - MvPolynomial.X 1 ^ m
  MvPolynomial.aeval
    ![x, MvPolynomial.X 1 - MvPolynomial.X 0 ^ m, MvPolynomial.X 0 - x ^ m]

theorem calTo_from (m : ℕ) :
    (calTo m).comp (calFrom m) = AlgHom.id ℂ CalRing := by
  ext i
  fin_cases i <;> simp [calFrom, calTo, calF, calV, calW]

theorem calFrom_to (m : ℕ) :
    (calFrom m).comp (calTo m) = AlgHom.id ℂ CalRing := by
  ext i
  fin_cases i <;> simp [calFrom, calTo, calF, calV, calW]

noncomputable def calEquiv (m : ℕ) : CalRing ≃ₐ[ℂ] CalRing :=
  AlgEquiv.ofAlgHom (calTo m) (calFrom m) (calTo_from m) (calFrom_to m)

theorem calF_isCoordinate (m : ℕ) : IsCoordinate 3 (calF m) := by
  refine ⟨calEquiv m, 2, ?_⟩
  change calTo m (MvPolynomial.X 2) = calF m
  simp [calTo]
```
