```lean
namespace ReflectionChart

open scoped Polynomial

private theorem derivative_nil {S : Type*} [CommRing S] (p : S[X]) :
    ∃ n : ℕ, Polynomial.derivative^[n] p = 0 := by
  suffices H : ∀ m : ℕ, ∀ q : S[X], q.natDegree = m →
      ∃ n : ℕ, Polynomial.derivative^[n] q = 0 from H _ p rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro q hq
    by_cases hz : m = 0
    · refine ⟨1, ?_⟩
      change q.derivative = 0
      rw [Polynomial.eq_C_of_natDegree_eq_zero (hq.trans hz), Polynomial.derivative_C]
    · have hlt : q.derivative.natDegree < q.natDegree := by
        first
        | apply Polynomial.natDegree_derivative_lt <;> omega
        | have h : q.derivative.natDegree ≤ q.natDegree - 1 := by
            first | exact Polynomial.natDegree_derivative_le q
                  | exact Polynomial.natDegree_derivative_le
                  | exact?
          omega
      obtain ⟨n, hn⟩ := ih _ (hlt.trans_eq hq) q.derivative rfl
      exact ⟨n+1, by rwa [Function.iterate_succ_apply]⟩

theorem commuting_LND_of_coefficient_chart
    {S A : Type*} [CommRing S] [Algebra ℂ S] [CommRing A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] S[X]) (s : A →ₐ[ℂ] A) (v : S →ₐ[ℂ] S)
    (hs : ∀ r, e (s r) = (e r).map v.toRingHom) :
    ∃ D : Derivation ℂ A A, D (e.symm Polynomial.X) = 1 ∧
      (∀ r : A, ∃ n : ℕ, D^[n] r = 0) ∧ (∀ r : A, s (D r) = D (s r)) := by
  let L : A →ₗ[ℂ] A := e.symm.toLinearMap.comp
    (((Polynomial.derivative : S[X] →ₗ[S] S[X]).restrictScalars ℂ).comp e.toLinearMap)
  have hL (r : A) : L r = e.symm (e r).derivative := rfl
  let D : Derivation ℂ A A := {
    toLinearMap := L
    map_one_eq_zero' := by simp [hL]
    leibniz' := by
      intro a b
      simp only [hL, map_mul, Polynomial.derivative_mul, map_add,
        AlgEquiv.symm_apply_apply, smul_eq_mul]
      ring }
  have hD (r : A) : D r = e.symm (e r).derivative := rfl
  have ed (r : A) : e (D r) = (e r).derivative := by rw [hD, AlgEquiv.apply_symm_apply]
  refine ⟨D, by simp [hD], ?_, ?_⟩
  · intro r
    obtain ⟨n, hn⟩ := derivative_nil (e r)
    have iter (j : ℕ) : e (D^[j] r) = Polynomial.derivative^[j] (e r) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ed, ih, Function.iterate_succ_apply']
    exact ⟨n, e.injective (by rw [iter, hn, map_zero])⟩
  · intro r
    apply e.injective
    rw [hs, ed, ed, hs]
    first | simp only [Polynomial.derivative_map]
          | exact?

theorem commuting_LND_of_reflection_chart
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] (ℂ[X])[X]) (s : A →ₐ[ℂ] A)
    (hfix : e (s (e.symm Polynomial.X)) = Polynomial.X)
    (hneg : e (s (e.symm (Polynomial.C Polynomial.X))) = -Polynomial.C Polynomial.X) :
    ∃ D : Derivation ℂ A A, D (e.symm Polynomial.X) = 1 ∧
      (∀ r : A, ∃ n : ℕ, D^[n] r = 0) ∧ (∀ r : A, s (D r) = D (s r)) := by
  let v : ℂ[X] →ₐ[ℂ] ℂ[X] := Polynomial.aeval (-Polynomial.X : ℂ[X])
  let g := (e.toAlgHom.comp s).comp e.symm.toAlgHom
  let c : ℂ[X] →ₐ[ℂ] (ℂ[X])[X] := Polynomial.CAlgHom
  have hC : g.comp c = c.comp v := by
    apply Polynomial.algHom_ext
    change e (s (e.symm (Polynomial.C Polynomial.X))) =
      Polynomial.C (Polynomial.aeval (-Polynomial.X : ℂ[X]) Polynomial.X)
    rw [Polynomial.aeval_X, map_neg, hneg]
  have gC (p : ℂ[X]) : g (Polynomial.C p) = Polynomial.C (v p) :=
    DFunLike.congr_fun hC p
  have gX : g Polynomial.X = Polynomial.X := hfix
  have hom (p : (ℂ[X])[X]) : g p = p.map v.toRingHom := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.map_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, gC, map_pow, gX,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      rfl
  apply commuting_LND_of_coefficient_chart e s v
  intro r
  simpa only [g, AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply] using hom (e r)

end ReflectionChart
```
