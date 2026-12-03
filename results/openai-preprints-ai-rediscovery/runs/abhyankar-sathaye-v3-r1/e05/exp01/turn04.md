```lean
section NormalDerivative
variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem normalIterAdd (D : Derivation ℂ A A) (r : ℕ) (a b : A) :
    D^[r] (a + b) = D^[r] a + D^[r] b := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem normalIterConstMul (D : Derivation ℂ A A) {a : A} (ha : D a = 0)
    (b : A) (r : ℕ) : D^[r] (a * b) = a * D^[r] b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', ih, D.leibniz, smul_eq_mul, ha, mul_zero,
      add_zero]

theorem normalIterTopMul (D : Derivation ℂ A A) :
    ∀ (i j : ℕ) (a b : A), D^[i+1] a = 0 → D^[j+1] b = 0 →
      D^[i+j] (a*b) = ((i+j).choose i : A) * D^[i] a * D^[j] b := by
  intro i
  induction i with
  | zero =>
    intro j a b ha hb
    have h : D a = 0 := by simpa using ha
    simp [normalIterConstMul D h]
  | succ i hi =>
    intro j
    induction j with
    | zero =>
      intro a b ha hb
      have h : D b = 0 := by simpa using hb
      rw [mul_comm a b, Nat.add_zero, normalIterConstMul D h]
      simp [mul_comm]
    | succ j hj =>
      intro a b ha hb
      have h₁ := hi (j+1) (D a) b (by rw [← Function.iterate_succ_apply]; exact ha) hb
      have h₂ := hj a (D b) ha (by rw [← Function.iterate_succ_apply]; exact hb)
      calc
        _ = D^[i.succ+j] (a * D b + D a * b) := by
          change D^[(i.succ+j).succ] (a * b) = _
          rw [Function.iterate_succ_apply]
          simp only [D.leibniz, smul_eq_mul, mul_comm b (D a)]
        _ = _ := by
          rw [normalIterAdd, h₂, show i.succ + j = i + j.succ by omega, h₁,
            show i.succ + j.succ = (i + j.succ).succ by omega,
            Nat.choose_succ_succ, Nat.cast_add]
          simp only [Function.iterate_succ_apply]
          ring

theorem normalIterVanish (D : Derivation ℂ A A) (a : A) {r s : ℕ}
    (hrs : r ≤ s) (hr : D^[r] a = 0) : D^[s] a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [Nat.add_comm r k, Function.iterate_add_apply, hr]
  clear hrs
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem normalLast (D : Derivation ℂ A A) (a : A) (ha : a ≠ 0)
    (hn : ∃ n : ℕ, D^[n] a = 0) : ∃ i : ℕ, D^[i] a ≠ 0 ∧ D^[i+1] a = 0 := by
  classical
  have hh := Nat.find_spec hn
  cases he : Nat.find hn with
  | zero => rw [he] at hh; exact (ha hh).elim
  | succ i =>
    refine ⟨i, fun h => ?_, he ▸ hh⟩
    have ht := Nat.find_min' hn h
    omega

theorem normalDerivative_exact [IsDomain A] [CharZero A] (D : Derivation ℂ A A)
    {F K c : A} (hF : ∃ n : ℕ, D^[n] F = 0) (hK : ∃ n : ℕ, D^[n] K = 0)
    (hc : D c = 0) (hn : D F ≠ 0) (h : D F = c + F*K) : K = 0 := by
  by_contra hk
  have hf : F ≠ 0 := by rintro rfl; exact hn (map_zero D)
  obtain ⟨i, hfi, hi⟩ := normalLast D F hf hF
  obtain ⟨j, hkj, hj⟩ := normalLast D K hk hK
  have hip : i ≠ 0 := by rintro rfl; exact hn (by simpa using hi)
  have hc' : D^[i+j] c = 0 := normalIterVanish D c (r := 1) (by omega) (by simpa using hc)
  have hl : D^[i+j] (D F) = 0 := by
    rw [← Function.iterate_succ_apply]
    exact normalIterVanish D F (by omega) hi
  rw [h, normalIterAdd, hc', zero_add, normalIterTopMul D i j F K hi hj] at hl
  have hcast : ((i+j).choose i : A) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show i ≤ i+j by omega)).ne'
  exact (mul_ne_zero (mul_ne_zero hcast hfi) hkj) hl
end NormalDerivative

open MvPolynomial in
theorem normalDerivative_of_residue {n : ℕ} {F : MvPolynomial (Fin n) ℂ}
    (hF : QuotientIsPolynomialRing n F)
    (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (hD : ∀ a, ∃ k : ℕ, D^[k] a = 0) {c : ℂ} (hc : c ≠ 0)
    (h : Ideal.Quotient.mk (Ideal.span {F}) (D F) =
         Ideal.Quotient.mk (Ideal.span {F}) (C c)) : D F = C c := by
  obtain ⟨e⟩ := hF
  let ψ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hψ : ψ (D F) = C c := (congrArg e h).trans (ψ.commutes c)
  have hn : D F ≠ 0 := by
    intro hz
    apply hc
    apply MvPolynomial.C_injective (σ := Fin (n-1))
    simpa [hz] using hψ.symm
  obtain ⟨K, hK⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have he : D F = C c + F*K := by rw [← hK]; abel
  have hk := normalDerivative_exact D (hD F) (hD K) (D.map_algebraMap c) hn he
  simpa [hk] using he

#check Derivation.ker
#check Derivation.leibniz_pow
#check Polynomial.derivative_surjective
#check Polynomial.integral
#check Polynomial.derivative_integral
#check Polynomial.eq_C_of_derivative_eq_zero
#check Polynomial.natDegree_derivative_lt
#check Polynomial.induction_on'
#check Polynomial.induction_on
#check Polynomial.X_mul_divX_add
#check Polynomial.mapAlgEquiv
#check MvPolynomial.finSuccEquiv
#check MvPolynomial.finSuccEquiv_X_zero
```
