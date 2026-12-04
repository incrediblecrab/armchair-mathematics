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
  have hx : D x ≠ 0 := hn x (MvPolynomial.X_ne_zero 0)
  have hy : D y ≠ 0 := hn y (MvPolynomial.X_ne_zero 1)
  have hz : D z ≠ 0 := hn z (MvPolynomial.X_ne_zero 2)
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

theorem exposed_control_not_polynomial_quotient :
    ¬ QuotientIsPolynomialRing 3
      (X 0 + X 1 + (X 0)^2 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) := by
  classical
  let R := MvPolynomial (Fin 3) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let F := x + y + x^2 * y * z
  let p := 1 + x^2 * z
  let s := 1 + x * y * z
  change ¬ QuotientIsPolynomialRing 3 F
  rintro ⟨e⟩
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let ψ := e.toAlgHom.comp q
  have hqF : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))
  have hF : ψ F = 0 := by
    change e (q F) = 0
    rw [hqF, map_zero]
  have hid : p * s = 1 + x*z*F := by dsimp [p,s,F]; ring
  have hps : ψ p * ψ s = 1 := by rw [← map_mul, hid, map_add, map_mul, hF]; simp
  have hu : IsUnit (ψ p) := isUnit_of_mul_isUnit_left (hps.symm ▸ isUnit_one)
  have hc := totalDegree_eq_zero_iff_eq_C.mp
    (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  let a := (ψ p).coeff 0
  have he : q p = q (C a) := e.injective (hc.trans (ψ.commutes a).symm)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have point (u v w : ℂ) (h : u + v + u^2*v*w = 0) : 1 + u^2*w = a := by
    let ev := MvPolynomial.eval (![u,v,w] : Fin 3 → ℂ)
    have hx : ev x = u := MvPolynomial.eval_X _ _
    have hy : ev y = v := MvPolynomial.eval_X _ _
    have hz : ev z = w := MvPolynomial.eval_X _ _
    have h₁ : ev F = 0 := by simpa only [F,map_add,map_mul,map_pow,hx,hy,hz] using h
    have h₂ := congrArg ev hg
    change ev (p - C a) = ev (F*g) at h₂
    rw [map_sub,map_mul,h₁,zero_mul,sub_eq_zero] at h₂
    simpa only [p,map_add,map_one,map_mul,map_pow,hx,hz,ev,MvPolynomial.eval_C] using h₂
  have h₀ := point 0 0 0 (by norm_num)
  have h₁ := point 1 1 (-2) (by norm_num)
  norm_num at h₀ h₁
  linear_combination h₀ - h₁
```
