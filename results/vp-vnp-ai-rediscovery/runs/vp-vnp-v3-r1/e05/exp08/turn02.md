```lean
namespace LowSpanLayers

variable {F V : Type} [Field F]

noncomputable def scaleX (p : MvPolynomial V F) :
    Polynomial (MvPolynomial V F) :=
  aeval (fun v => Polynomial.C (X v : MvPolynomial V F) * Polynomial.X) p

theorem scaleX_C (a : F) :
    scaleX (C a : MvPolynomial V F) = Polynomial.C (C a) := by
  simp [scaleX, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem scaleX_X (v : V) :
    scaleX (X v : MvPolynomial V F) = Polynomial.C (X v) * Polynomial.X := by
  simp [scaleX]

theorem scaleX_add (p q : MvPolynomial V F) :
    scaleX (p + q) = scaleX p + scaleX q := by
  simp [scaleX]

theorem scaleX_mul (p q : MvPolynomial V F) :
    scaleX (p * q) = scaleX p * scaleX q := by
  simp [scaleX]

theorem scaleX_zeroCoeff (p : MvPolynomial V F) :
    (scaleX p).coeff 0 = C (constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleX_C]
  | add p q hp hq => simp [scaleX_add, hp, hq]
  | mul_X p v _ => simp [scaleX_mul, scaleX_X, mul_assoc]

theorem scaleX_eval_one (p : MvPolynomial V F) :
    (scaleX p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleX_C]
  | add p q hp hq => simp [scaleX_add, hp, hq]
  | mul_X p v hp => simp [scaleX_mul, scaleX_X, hp]

#check Polynomial.natDegree_le_iff_coeff_eq_zero
#check Polynomial.natDegree_sum_le
#check Polynomial.natDegree_pow_le
#check Polynomial.natDegree_prod_le
#check Polynomial.eval_eq_sum_range
#check Polynomial.sum_range_C_mul_X_pow_eq
#check Polynomial.coeff_mul
#check Polynomial.coeff_mul_X
#check Finset.Nat.sum_antidiagonal_eq_sum_range_succ
#check MvPolynomial.aeval_monomial
#check MvPolynomial.as_sum
#check MvPolynomial.sum_homogeneousComponent
#check MvPolynomial.homogeneousComponent_mul
#check MvPolynomial.homogeneousComponent_zero
#check MvPolynomial.homogeneousComponent_eq_zero
#check MvPolynomial.totalDegree_map_le
#check MvPolynomial.coeff_C_mul
#check MvPolynomial.coeff_sum
#check MvPolynomial.coeff_map
#check LinearMap.exists_leftInverse_of_injective
#check LinearMap.exists_leftInverse
#check LinearMap.exists_rightInverse_of_surjective
#check Module.Dual.exists_apply_eq_one
#check exists_dual_vector
#check Algebra.linearMap
#check FaithfulSMul.algebraMap_injective

section Reconstruction

variable {E : Type} [Field E] [Algebra F E]

example : ∃ φ : E →ₗ[F] F, φ 1 = 1 := by
  exact?

theorem reconstruct {ι : Type} (I : Finset ι) (w : ι → E)
    (q : ι → MvPolynomial V F) (f : MvPolynomial V F)
    (φ : E →ₗ[F] F) (hφ : φ 1 = 1)
    (he : MvPolynomial.map (algebraMap F E) f =
      ∑ i ∈ I, C (w i) * MvPolynomial.map (algebraMap F E) (q i)) :
    f = ∑ i ∈ I, C (φ (w i)) * q i := by
  classical
  ext d
  have h := congrArg (fun p : MvPolynomial V E => φ (p.coeff d)) he
  have hr (a : F) (b : E) : φ (b * algebraMap F E a) = a * φ b := by
    rw [mul_comm, ← Algebra.smul_def, φ.map_smul]
    rfl
  have h1 (a : F) : φ (algebraMap F E a) = a := by
    simpa [hφ] using hr a 1
  simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, hr, h1, mul_comm] using h

end Reconstruction
end LowSpanLayers

#check LowSpan.Make
```
