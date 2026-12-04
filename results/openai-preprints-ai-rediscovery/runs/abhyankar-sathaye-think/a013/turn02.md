```lean
open MvPolynomial
open scoped Polynomial

private theorem power_sum_ne_parameter (p q : ℂ[X]) (a b : ℕ) :
    p ^ (a + 2) + q ^ (b + 3) ≠ Polynomial.X := by
  intro h
  let A : ℂ := (a + 2 : ℕ)
  let B : ℂ := (b + 3 : ℕ)
  have dp (r : ℂ[X]) (k : ℕ) :
      (r ^ (k + 1)).derivative = ((k + 1 : ℕ) : ℂ[X]) * r ^ k * r.derivative := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ r (k + 1), Polynomial.derivative_mul, ih]
      simp only [Nat.cast_succ, pow_succ]
      ring
  have hd : Polynomial.C A * p ^ (a + 1) * p.derivative +
      Polynomial.C B * q ^ (b + 2) * q.derivative = 1 := by
    have e := congrArg Polynomial.derivative h
    rw [Polynomial.derivative_add, dp p (a + 1), dp q (b + 2),
      Polynomial.derivative_X] at e
    simpa only [A, B, map_natCast] using e
  have h₀ : p.eval 0 ^ (a + 2) + q.eval 0 ^ (b + 3) = 0 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X] using
      congrArg (Polynomial.eval (0 : ℂ)) h
  have hp₀ : p.eval 0 ≠ 0 := by
    intro hp
    have hq : q.eval 0 = 0 := by
      by_contra hn
      exact pow_ne_zero _ hn (by simpa [hp] using h₀)
    have e := congrArg (Polynomial.eval (0 : ℂ)) hd
    simp [hp, hq] at e
  have hq₀ : q.eval 0 ≠ 0 := by
    intro hq
    exact pow_ne_zero _ hp₀ (by simpa [hq] using h₀)

  let W (k : ℂ) (r : ℂ[X]) := Polynomial.C k * (Polynomial.X * r.derivative) - r
  have wne (k : ℂ) (r : ℂ[X]) (hr : r.eval 0 ≠ 0) : W k r ≠ 0 := by
    intro hz
    have e := congrArg (Polynomial.eval (0 : ℂ)) hz
    exact hr (by simpa [W] using e)
  have wdeg (k : ℂ) (r : ℂ[X]) : (W k r).natDegree ≤ r.natDegree := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ le_rfl)
    by_cases hr : r.natDegree = 0
    · have he : r.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hr, Polynomial.derivative_C]
      simp [he]
    · have he := Polynomial.natDegree_derivative_lt hr
      calc
        _ ≤ (Polynomial.C k : ℂ[X]).natDegree +
            (Polynomial.X * r.derivative).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (Polynomial.C k : ℂ[X]).natDegree +
            ((Polynomial.X : ℂ[X]).natDegree + r.derivative.natDegree) :=
          Nat.add_le_add le_rfl Polynomial.natDegree_mul_le
        _ ≤ r.natDegree := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega

  -- Eliminating the parameter and its derivative gives two opposing degree bounds.
  have d₁ : q ^ (b + 2) ∣ W A p := by
    refine ⟨Polynomial.C A * q * p.derivative - Polynomial.C B * p * q.derivative, ?_⟩
    dsimp only [W]
    rw [← h]
    simp only [pow_succ] at hd ⊢
    linear_combination p * hd
  have d₂ : p ^ (a + 1) ∣ W B q := by
    refine ⟨Polynomial.C B * p * q.derivative - Polynomial.C A * q * p.derivative, ?_⟩
    dsimp only [W]
    rw [← h]
    simp only [pow_succ] at hd ⊢
    linear_combination q * hd
  have l₁ := (Polynomial.natDegree_le_of_dvd d₁ (wne A p hp₀)).trans (wdeg A p)
  have l₂ := (Polynomial.natDegree_le_of_dvd d₂ (wne B q hq₀)).trans (wdeg B q)
  simp only [Polynomial.natDegree_pow, Nat.add_mul, Nat.mul_add, Nat.one_mul,
    Nat.mul_one] at l₁ l₂
  have hp : p.natDegree = 0 := by omega
  have hq : q.natDegree = 0 := by omega
  have hl := Polynomial.natDegree_add_le (p ^ (a + 2)) (q ^ (b + 3))
  rw [h] at hl
  simpa [Polynomial.natDegree_pow, hp, hq] using hl

/-- No translate of this power sum is a coordinate: a coordinate chart would
restrict to a polynomial line on which the untranslated sum is the parameter. -/
theorem translated_power_sum_not_coordinate {n : ℕ} (U V : MvPolynomial (Fin n) ℂ)
    (a b : ℕ) (c : ℂ) :
    ¬ IsCoordinate n (U ^ (a + 2) + V ^ (b + 3) - C c) := by
  rintro ⟨φ, i, hi⟩
  let s : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ[X] :=
    aeval (fun _ => Polynomial.X - Polynomial.C c)
  let f := s.comp φ.symm.toAlgHom
  have h : f (U ^ (a + 2) + V ^ (b + 3) - C c) = Polynomial.X - Polynomial.C c := by
    rw [← hi]
    change s (φ.symm (φ (X i))) = _
    rw [AlgEquiv.symm_apply_apply]
    exact MvPolynomial.aeval_X _ _
  have fc : f (C c) = Polynomial.C c := f.commutes c
  simp only [map_sub, map_add, map_pow, fc] at h
  apply power_sum_ne_parameter (f U) (f V) a b
  linear_combination h
```
