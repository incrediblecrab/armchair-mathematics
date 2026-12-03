```lean
open Polynomial in
private theorem integrate_in_slice_subalgebra
    {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (F : B →ₐ[ℂ] Polynomial A)
    (hF : ∀ b : B, ∃ d : B, (F b).derivative = F d)
    (u : B) (hu : (F u).derivative = 1) (b : B) :
    ∃ p : B, (F p).derivative = F b := by
  have aux (m : ℕ) : ∀ b : B, (F b).natDegree = m → ∀ k : ℕ,
      ∃ p : B, (F p).derivative = (F u) ^ k * F b := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro b hb k
      obtain ⟨q, hq⟩ : ∃ q : B,
          (F q).derivative = (F u) ^ (k + 1) * (F b).derivative := by
        by_cases hz : (F b).natDegree = 0
        · refine ⟨0, ?_⟩
          rw [eq_C_of_natDegree_eq_zero hz, derivative_C]
          simp
        · obtain ⟨d, hd⟩ := hF b
          have hlt : (F d).natDegree < m := by
            rw [← hb, ← hd]
            exact natDegree_derivative_lt hz
          rw [hd]
          exact ih _ hlt d rfl (k + 1)
      have hd : (F (u ^ (k + 1) * b - q)).derivative =
          ((k + 1 : ℕ) : Polynomial A) * ((F u) ^ k * F b) := by
        simp [derivative_sub, derivative_mul, derivative_pow, hu, hq, nsmul_eq_mul] <;> ring
      have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hc : algebraMap ℂ (Polynomial A) (((k : ℂ) + 1)⁻¹) *
          ((k + 1 : ℕ) : Polynomial A) = 1 := by
        simpa only [map_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
          using congrArg (algebraMap ℂ (Polynomial A)) (inv_mul_cancel₀ hk)
      have hzero (c : ℂ) : (algebraMap ℂ (Polynomial A) c).derivative = 0 := by
        simp [Polynomial.algebraMap_apply]
      refine ⟨algebraMap ℂ B (((k : ℂ) + 1)⁻¹) * (u ^ (k + 1) * b - q), ?_⟩
      rw [map_mul, F.commutes, derivative_mul, hd]
      simp only [hzero, zero_mul, mul_zero, zero_add, add_zero, ← mul_assoc, hc, one_mul]
  simpa using aux (F b).natDegree b rfl 0

open Polynomial in
theorem cancellation_of_triangular_derivative_with_base_slice
    (A B : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (e : Polynomial A ≃ₐ[ℂ] Polynomial B)
    (hB : ∀ b : B, ∃ d : B, (e.symm (C b)).derivative = e.symm (C d))
    (hX : ∃ d : B, (e.symm X).derivative = e.symm (C d))
    (hs : ∃ u : B, (e.symm (C u)).derivative = 1) :
    Nonempty (A ≃ₐ[ℂ] B) := by
  let F : B →ₐ[ℂ] Polynomial A := e.symm.toAlgHom.comp Polynomial.CAlgHom
  obtain ⟨u, hu⟩ := hs
  obtain ⟨d, hd⟩ := hX
  obtain ⟨p, hp⟩ := integrate_in_slice_subalgebra F hB u hu d
  change (e.symm (C p)).derivative = e.symm (C d) at hp
  let H := ((Polynomial.algEquivAevalXAddC (u - p)).restrictScalars ℂ).trans e.symm
  have hx : H X = e.symm X + (e.symm (C u) - e.symm (C p)) := by
    change e.symm (Polynomial.algEquivAevalXAddC (u - p) X) = _
    rw [Polynomial.algEquivAevalXAddC_apply, aeval_X, map_add, map_sub, map_sub]
  have hder : (H X).derivative = 1 := by
    rw [hx, derivative_add, derivative_sub, hu, hd, hp]
    abel
  let r := H X - X
  have hr : r.derivative = 0 := by simp [r, derivative_sub, hder]
  let a := r.coeff 0
  have he : H X - X = C a := eq_C_of_derivative_eq_zero hr
  have hf : H X = X + C a := by linear_combination he
  let T := (Polynomial.algEquivAevalXAddC (-a)).restrictScalars ℂ
  have hT : (H.trans T) X = X := by
    change Polynomial.algEquivAevalXAddC (-a) (H X) = X
    rw [hf, Polynomial.algEquivAevalXAddC_apply, map_add, aeval_X, aeval_C]
    change X + C (-a) + C a = X
    rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
  obtain ⟨g⟩ := qc_descend (H.trans T) hT
  exact ⟨g.symm⟩
```
