```lean
open MvPolynomial
open scoped Polynomial

theorem motion_trivial_of_full_support_divisor {n : ℕ}
    (D : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ))
    (h0 : ∀ p, Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ) (D p) = p)
    {M : MvPolynomial (Fin n) ℂ} (hM : M ≠ 0)
    (hdiv : ∀ i, X i ∣ M) (hfix : D M = Polynomial.C M) :
    D = Polynomial.CAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  have hd : D (X i) ∣ Polynomial.C M := hfix ▸ map_dvd D (hdiv i)
  have hc : (Polynomial.C M : Polynomial (MvPolynomial (Fin n) ℂ)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr hM
  have hz : (D (X i)).natDegree = 0 := by
    simpa using Polynomial.natDegree_le_of_dvd hd hc
  obtain ⟨a, ha⟩ : ∃ a, D (X i) = Polynomial.C a :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hz⟩
  have he := h0 (X i)
  rw [ha] at he
  have hca : Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ) (Polynomial.C a) = a :=
    (Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ)).commutes a
  exact ha.trans (congrArg Polynomial.C (hca.symm.trans he))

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
    have hx : ev x = u := MvPolynomial.eval_X 0
    have hy : ev y = v := MvPolynomial.eval_X 1
    have hz : ev z = w := MvPolynomial.eval_X 2
    have h₁ : ev F = 0 := by simpa only [F,map_add,map_mul,map_pow,hx,hy,hz] using h
    have h₂ := congrArg ev hg
    change ev (p - C a) = ev (F*g) at h₂
    rw [map_sub,map_mul,h₁,zero_mul,sub_eq_zero] at h₂
    simpa only [p,map_add,map_one,map_mul,map_pow,hx,hz,ev,MvPolynomial.eval_C] using h₂
  have h₀ := point 0 0 0 (by norm_num)
  have h₁ := point 1 1 (-2) (by norm_num)
  norm_num at h₀ h₁
  exact (by norm_num : (1 : ℂ) ≠ -1) (h₀.trans h₁.symm)
```
