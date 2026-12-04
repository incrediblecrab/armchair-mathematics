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
    exact (Polynomial.X_ne_zero (R := R)) (by simpa using hh)

theorem exposed_control_noncoordinate :
    ¬ IsCoordinate 3
      (X 0 + X 1 + (X 0)^2 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) := by
  classical
  let R := MvPolynomial (Fin 3) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let F := x + y + x^2 * y * z
  intro hc
  obtain ⟨D, h0, hF, hmove⟩ := coordinate_has_polynomial_motion (F := F) hc
  have hn (r : R) (hr : r ≠ 0) : D r ≠ 0 := by
    intro he
    exact hr (by rw [← h0 r, he, map_zero])
  have hx : D x ≠ 0 := hn x MvPolynomial.X_ne_zero
  have hy : D y ≠ 0 := hn y MvPolynomial.X_ne_zero
  have hz : D z ≠ 0 := hn z MvPolynomial.X_ne_zero
  have he : D x ^ 2 * D y * D z = Polynomial.C F - (D x + D y) := by
    change D (x + y + x^2 * y * z) = Polynomial.C F at hF
    rw [map_add, map_add, map_mul, map_mul, map_pow] at hF
    linear_combination hF
  have hd := Polynomial.natDegree_sub_le (Polynomial.C F) (D x + D y)
  rw [← he, Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero 2 hx) hy) hz,
    Polynomial.natDegree_mul (pow_ne_zero 2 hx) hy, Polynomial.natDegree_pow,
    Polynomial.natDegree_C, Nat.zero_max] at hd
  have hab := Polynomial.natDegree_add_le (D x) (D y)
  have fixed (r : R) (hr : (D r).natDegree = 0) : D r = Polynomial.C r := by
    obtain ⟨a, ha⟩ : ∃ a : R, D r = Polynomial.C a :=
      ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hr⟩
    have h := h0 r
    rw [ha] at h
    have har : a = r := (show Polynomial.aeval (0 : R) (Polynomial.C a) = a from
      (Polynomial.aeval (0 : R)).commutes a).symm.trans h
    exact ha.trans (congrArg Polynomial.C har)
  have ex := fixed x (by omega)
  have ez := fixed z (by omega)
  have hprod :
      (D y - Polynomial.C y) * Polynomial.C (1 + x^2*z) = 0 := by
    rw [ex, ez] at he
    dsimp only [F] at he
    simp only [map_add, map_mul, map_pow, map_one] at he ⊢
    linear_combination he
  have hnfac : (1 + x^2*z : R) ≠ 0 := by
    intro h
    have hh := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℂ))) h
    simpa [x, z] using hh
  have ey := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
    (Polynomial.C_ne_zero.mpr hnfac))
  apply hmove
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact ex
  · exact ey
  · exact ez
```
