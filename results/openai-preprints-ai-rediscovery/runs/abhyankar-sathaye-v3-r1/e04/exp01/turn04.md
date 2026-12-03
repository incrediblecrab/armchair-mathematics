```lean
#find IsJacobsonRing ℤ
#find _ → IsJacobsonRing _
#find IsJacobsonRing _ ↔ _
#find Ideal.jacobson (⊥ : Ideal ℤ) = ⊥
#find Ideal.jacobson (⊥ : Ideal _) = ⊥
#check IsJacobsonRing.mk
#check Ideal.IsPrime.isMaximal
#check IsPrincipalIdealRing.isMaximal_of_irreducible
#check Int.instIsPrincipalIdealRing
#check Field.toIsField
#check CharP.charP_to_charZero
#check CharP.charP_zero_iff
#check Algebra.IsIntegral.of_finite
#check IsScalarTower.of_algebraMap_eq
#check MvPolynomial.bind₁_X_right
#check MvPolynomial.algHom_ext
#check MvPolynomial.aeval_X
#check Ideal.Quotient.mkₐ_surjective
#check Ideal.Quotient.eq
#check Ideal.mem_span_singleton
#check MvPolynomial.eval_zero
#check MvPolynomial.eval_eq'
#check MvPolynomial.eval_bind₁
#check MvPolynomial.eval_map
#check MvPolynomial.map_X
#check MvPolynomial.eval₂Hom_monomial

example (K : Type) [Field K] [IsJacobsonRing ℤ] [Algebra.FiniteType ℤ K] [CharZero K] :
    False := by
  haveI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  exact Int.not_isField (isField_of_isIntegral_of_isField (S := K)
    (show Function.Injective (algebraMap ℤ K) from Int.cast_injective) (Field.toIsField K))

example (K : Type) [Field K] [Module.Finite ℤ K] (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] :
    Finite K := by
  letI := ZMod.algebra K p
  haveI : Module.Finite (ZMod p) K := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) K
  exact Module.finite_of_finite (ZMod p)

open MvPolynomial

structure FiberChart {R σ τ : Type*} [CommRing R] (F : MvPolynomial σ R) where
  a : σ → MvPolynomial τ R
  b : τ → MvPolynomial σ R
  H : σ → MvPolynomial σ R
  vanish : bind₁ a F = 0
  leftInv : ∀ j, bind₁ a (b j) = X j
  rightMod : ∀ i, X i - bind₁ b (a i) = F * H i

theorem chart_of_quotient {R σ τ : Type*} [CommRing R] (F : MvPolynomial σ R)
    (e : (MvPolynomial σ R ⧸ Ideal.span {F}) ≃ₐ[R] MvPolynomial τ R) :
    Nonempty (FiberChart (τ := τ) F) := by
  classical
  let q := Ideal.Quotient.mkₐ R (Ideal.span {F})
  let a (i : σ) := e (q (X i))
  have he : bind₁ a = e.toAlgHom.comp q := by ext i; simp [a]
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  choose b hb using fun j : τ => hq (e.symm (X j))
  have he' : q.comp (bind₁ b) = e.symm.toAlgHom := by ext j; simpa using hb j
  have hz : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hr (i : σ) : ∃ h, X i - bind₁ b (a i) = F * h := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    change q (X i) = (q.comp (bind₁ b)) (a i)
    simp [he', a]
  choose H hH using hr
  refine ⟨⟨a, b, H, ?_, ?_, hH⟩⟩
  · simp [he, hz]
  · intro j
    simp [he, hb]
```
