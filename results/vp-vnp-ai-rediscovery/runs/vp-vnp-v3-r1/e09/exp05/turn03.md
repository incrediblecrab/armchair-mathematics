```lean
def probeEvalIdeal {H V : Type} (J : Type)
    (D : MvPolynomial V (MvPolynomial H ℤ)) :
    Ideal (MvPolynomial (J × V) (MvPolynomial H ℤ)) :=
  Ideal.span (Set.range fun j : J => rename (Prod.mk j) D)

theorem probe_certificate_excludes_fit {H V J K : Type} [Field K]
    (D : MvPolynomial V (MvPolynomial H ℤ))
    (b : MvPolynomial (J × V) ℤ)
    (hb : MvPolynomial.map (Int.castRingHom K) b ≠ 0)
    (hmem : MvPolynomial.map (C : ℤ →+* MvPolynomial H ℤ) b ∈ probeEvalIdeal J D)
    (θ : MvPolynomial H ℤ →+* K) : MvPolynomial.map θ D ≠ 0 := by
  intro hfit
  have swap (j : J) (p : MvPolynomial V (MvPolynomial H ℤ)) :
      MvPolynomial.map θ (rename (Prod.mk j) p) =
        rename (Prod.mk j) (MvPolynomial.map θ p) := by
    induction p using MvPolynomial.induction_on <;> simp_all
  have hk : probeEvalIdeal J D ≤ RingHom.ker (MvPolynomial.map θ) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change MvPolynomial.map θ (rename (Prod.mk j) D) = 0
    rw [swap, hfit, map_zero]
  have hcomp : θ.comp (C : ℤ →+* MvPolynomial H ℤ) = Int.castRingHom K :=
    Subsingleton.elim _ _
  have hc (z : ℤ) : θ (C z) = (Int.castRingHom K) z := DFunLike.congr_fun hcomp z
  have back (p : MvPolynomial (J × V) ℤ) :
      MvPolynomial.map θ (MvPolynomial.map (C : ℤ →+* MvPolynomial H ℤ) p) =
        MvPolynomial.map (Int.castRingHom K) p := by
    induction p using MvPolynomial.induction_on <;> simp_all
  apply hb
  rw [← back]
  exact hk hmem

#check Submodule.IsPrincipal.generator
#check Submodule.IsPrincipal.span_singleton_generator
#check Submodule.IsPrincipal.mem_iff_eq_smul_generator
#check Ideal.IsPrincipal
#check Ideal.mem_span_singleton
#check Ideal.span_induction
#check MvPolynomial.coeff_C_mul
#check MvPolynomial.coeff_sum
#check MvPolynomial.coeff_monomial
#check exists_isTranscendenceBasis_subset
#check AlgebraicIndependent.cardinalMk_le_trdeg
#check AlgebraicIndependent.lift_cardinalMk_le_trdeg
#check IntermediateField.trdeg_adjoin_le
#check Algebra.trdeg_add_eq
#check Algebra.trdeg_add_eq_of_isScalarTower
#check IsTranscendenceBasis.isAlgebraic
#check IsFractionRing.isAlgebraic_iff
```
