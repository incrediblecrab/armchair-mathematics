```lean
open MvPolynomial
open scoped Polynomial

private theorem fermat_line_rigid (p q : ℂ[X]) (a b : ℕ) {c : ℂ} (hc : c ≠ 0)
    (h : p ^ (a + 2) + q ^ (b + 2) = Polynomial.C c) :
    p = Polynomial.C (p.coeff 0) ∧ q = Polynomial.C (q.coeff 0) := by
  let A : ℂ := (a + 2 : ℕ)
  let B : ℂ := (b + 2 : ℕ)
  have ha : A ≠ 0 := by
    dsimp [A]
    exact_mod_cast (show a + 2 ≠ 0 by omega)
  have hb : B ≠ 0 := by
    dsimp [B]
    exact_mod_cast (show b + 2 ≠ 0 by omega)
  have dp (r : ℂ[X]) (k : ℕ) :
      (r ^ (k + 1)).derivative = ((k + 1 : ℕ) : ℂ[X]) * r ^ k * r.derivative := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ r (k + 1), Polynomial.derivative_mul, ih]
      simp only [Nat.cast_succ, pow_succ]
      ring
  have hd : Polynomial.C A * p ^ (a + 1) * p.derivative +
      Polynomial.C B * q ^ (b + 1) * q.derivative = 0 := by
    have e := congrArg Polynomial.derivative h
    rw [Polynomial.derivative_add, dp p (a + 1), dp q (b + 1), Polynomial.derivative_C] at e
    simpa only [A, B, map_natCast] using e
  have cancel (k : ℂ) (hk : k ≠ 0) {u v : ℂ[X]} (ht : u ∣ Polynomial.C k * v) :
      u ∣ v := by
    obtain ⟨t, ht⟩ := ht
    refine ⟨Polynomial.C k⁻¹ * t, ?_⟩
    calc
      v = (Polynomial.C k⁻¹ * Polynomial.C k) * v := by
        rw [← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]
      _ = u * (Polynomial.C k⁻¹ * t) := by rw [mul_assoc, ht]; ring
  have hqp : q ∣ p.derivative := by
    apply cancel (A * c) (mul_ne_zero ha hc)
    refine ⟨Polynomial.C A * q ^ (b + 1) * p.derivative -
      Polynomial.C B * p * q ^ b * q.derivative, ?_⟩
    rw [map_mul, ← h]
    simp only [pow_succ] at hd ⊢
    linear_combination p * hd
  have hpq : p ∣ q.derivative := by
    apply cancel (B * c) (mul_ne_zero hb hc)
    refine ⟨Polynomial.C B * p ^ (a + 1) * q.derivative -
      Polynomial.C A * q * p ^ a * p.derivative, ?_⟩
    rw [map_mul, ← h]
    simp only [pow_succ] at hd ⊢
    linear_combination q * hd
  have small (r : ℂ[X]) (hr : r.derivative ≠ 0) :
      r.derivative.natDegree < r.natDegree := by
    have hn : r ≠ 0 := fun e => hr (by simp [e])
    have hpos : 0 < r.natDegree := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hr (by rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.derivative_C])
    first
    | exact Polynomial.natDegree_derivative_lt hpos
    | exact Polynomial.natDegree_derivative_lt hpos.ne'
    | exact Polynomial.natDegree_derivative_lt r hpos
    | exact Polynomial.natDegree_derivative_lt r hpos.ne'
    | rw [Polynomial.natDegree_derivative]; omega
    | have e := Polynomial.degree_derivative_lt hn
      rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree hn] at e
      exact_mod_cast e
  have zp : p.derivative = 0 := by
    by_contra hp
    have zq : q.derivative = 0 := by
      by_contra hq
      have e₁ := Polynomial.natDegree_le_of_dvd hqp hp
      have e₂ := Polynomial.natDegree_le_of_dvd hpq hq
      have e₃ := small p hp
      have e₄ := small q hq
      omega
    have hn : p ≠ 0 := fun e => hp (by simp [e])
    exact (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero _ hn)) hp)
      (by simpa only [zq, mul_zero, add_zero] using hd)
  have zq : q.derivative = 0 := by
    by_contra hq
    have hn : q ≠ 0 := fun e => hq (by simp [e])
    exact (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hb) (pow_ne_zero _ hn)) hq)
      (by simpa only [zp, mul_zero, zero_add] using hd)
  have const_of_deriv (r : ℂ[X]) (hz : r.derivative = 0) : r = Polynomial.C (r.coeff 0) := by
    first
    | exact Polynomial.eq_C_of_derivative_eq_zero hz
    | exact Polynomial.derivative_eq_zero_iff.mp hz
    | ext k
      cases k with
      | zero => simp
      | succ k =>
        have e := congrArg (fun t : ℂ[X] => t.coeff k) hz
        have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        simpa [Polynomial.coeff_derivative, Polynomial.coeff_C, mul_eq_zero, hk] using e
  exact ⟨const_of_deriv p zp, const_of_deriv q zq⟩

/-- A unit of Fermat form on the proposed zero fiber forces both summands'
bases to be scalar on that fiber. This also applies to the cusp exponents 2 and 3. -/
theorem fermat_unit_residue {n : ℕ} {F U V : MvPolynomial (Fin n) ℂ}
    (hF : QuotientIsPolynomialRing n F) (a b : ℕ)
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {F}) (U ^ (a + 2) + V ^ (b + 2)))) :
    ∃ s t : ℂ, F ∣ U - C s ∧ F ∣ V - C t := by
  obtain ⟨e⟩ := hF
  let ψ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hu' : IsUnit (ψ (U ^ (a + 2) + V ^ (b + 2))) := hu.map e.toAlgHom
  obtain ⟨hc, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu'
  let c := (ψ (U ^ (a + 2) + V ^ (b + 2))).coeff 0
  have hc' : c ≠ 0 := isUnit_iff_ne_zero.mp hc
  have h : (ψ U) ^ (a + 2) + (ψ V) ^ (b + 2) = C c := by
    simpa only [map_add, map_pow] using
      (show ψ (U ^ (a + 2) + V ^ (b + 2)) = C c from totalDegree_eq_zero_iff_eq_C.mp hd)
  let z : Fin (n - 1) → ℂ := fun _ => 0
  have along (x : Fin (n - 1) → ℂ) :
      eval x (ψ U) = eval z (ψ U) ∧ eval x (ψ V) = eval z (ψ V) := by
    let S : MvPolynomial (Fin (n - 1)) ℂ →ₐ[ℂ] ℂ[X] :=
      aeval (fun i => Polynomial.C (x i) * Polynomial.X)
    have sC (d : ℂ) : S (C d) = Polynomial.C d := S.commutes d
    have sX (i) : S (X i) = Polynomial.C (x i) * Polynomial.X := aeval_X _ _
    have he := congrArg S h
    simp only [map_add, map_pow, sC] at he
    obtain ⟨hU, hV⟩ := fermat_line_rigid _ _ a b hc' he
    have spec (d : ℂ) (p : MvPolynomial (Fin (n - 1)) ℂ) :
        (S p).eval d = eval (fun i => x i * d) p := by
      induction p using MvPolynomial.induction_on with
      | C t => simp only [sC, Polynomial.eval_C, eval_C]
      | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
      | mul_X f i hf =>
        simp only [map_mul, sX, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, hf, eval_X]
    have same (p : MvPolynomial (Fin (n - 1)) ℂ)
        (hp : S p = Polynomial.C ((S p).coeff 0)) : eval x p = eval z p := by
      have h₁ := spec 1 p
      have h₀ := spec 0 p
      rw [hp, Polynomial.eval_C] at h₁ h₀
      simpa [z] using h₁.symm.trans h₀
    exact ⟨same _ hU, same _ hV⟩
  have descend (W : MvPolynomial (Fin n) ℂ)
      (hw : ∀ x : Fin (n - 1) → ℂ, eval x (ψ W) = eval z (ψ W)) :
      F ∣ W - C (eval z (ψ W)) := by
    have eq : ψ W = C (eval z (ψ W)) := by
      apply MvPolynomial.funext
      intro x
      simpa only [eval_C] using hw x
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
      (e.injective (eq.trans (ψ.commutes _).symm)))
  exact ⟨_, _, descend U (fun x => (along x).1), descend V (fun x => (along x).2)⟩
```
