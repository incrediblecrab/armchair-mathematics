```lean
namespace UniversalVerifier

-- The two endpoint terms are precisely the contributions that can be encoded
-- by linear predecessor weights, including when both predecessors coincide.
theorem coeff_mul_endpoints {A : Type} [CommSemiring A]
    (p q : Polynomial A) (k : ℕ) :
    (p * q).coeff (k + 1) =
      p.coeff 0 * q.coeff (k + 1) + q.coeff 0 * p.coeff (k + 1) +
        ∑ a ∈ Finset.range k, p.coeff (a + 1) * q.coeff (k - 1 - a + 1) := by
  have hc (n : ℕ) : (p * q).coeff n =
      ∑ a ∈ Finset.range (n + 1), p.coeff a * q.coeff (n - a) := by
    rw [Polynomial.coeff_mul]
    first
    | apply Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    | apply Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    | exact?
  let f (a : ℕ) := p.coeff a * q.coeff (k + 1 - a)
  have hm : (∑ a ∈ Finset.range k, f (a + 1)) =
      ∑ a ∈ Finset.range k, p.coeff (a + 1) * q.coeff (k - 1 - a + 1) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hak := Finset.mem_range.mp ha
    have he : k + 1 - (a + 1) = k - 1 - a + 1 := by omega
    simp only [f, he]
  rw [hc]
  change (∑ a ∈ Finset.range (k + 1 + 1), f a) = _
  rw [Finset.sum_range_succ f (k + 1), Finset.sum_range_succ' f k, hm]
  simp only [f, Nat.sub_zero, Nat.sub_self]
  ac_rfl

-- The auxiliary indeterminate records ordinary total degree in the inputs,
-- not the (possibly much larger) formal degree of the circuit.
noncomputable def scaleInputs {I R : Type} [CommSemiring R] :
    MvPolynomial I R →+* Polynomial (MvPolynomial I R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X)

@[simp] theorem scaleInputs_C {I R : Type} [CommSemiring R] (a : R) :
    scaleInputs (MvPolynomial.C a : MvPolynomial I R) =
      Polynomial.C (MvPolynomial.C a) := by
  simp [scaleInputs]

@[simp] theorem scaleInputs_X {I R : Type} [CommSemiring R] (i : I) :
    scaleInputs (MvPolynomial.X i : MvPolynomial I R) =
      Polynomial.C (MvPolynomial.X i) * Polynomial.X := by
  simp [scaleInputs]

theorem scaleInputs_eval_one {I R : Type} [CommSemiring R] (p : MvPolynomial I R) :
    (scaleInputs p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [Polynomial.eval_add, hp, hq]
  | mul_X p v hp => simp [Polynomial.eval_mul, hp]

theorem scaleInputs_coeff_zero {I R : Type} [CommSemiring R] (p : MvPolynomial I R) :
    (scaleInputs p).coeff 0 = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [Polynomial.mul_coeff_zero]

theorem scaled_product_gate {I R : Type} [CommSemiring R]
    (p q : MvPolynomial I R) (k : ℕ) :
    (scaleInputs (p * q)).coeff (k + 1) =
      MvPolynomial.C (MvPolynomial.constantCoeff q) * (scaleInputs p).coeff (k + 1) +
      MvPolynomial.C (MvPolynomial.constantCoeff p) * (scaleInputs q).coeff (k + 1) +
        ∑ a ∈ Finset.range k,
          (scaleInputs p).coeff (a + 1) * (scaleInputs q).coeff (k - 1 - a + 1) := by
  rw [map_mul, coeff_mul_endpoints, scaleInputs_coeff_zero, scaleInputs_coeff_zero]
  ac_rfl

#check MvPolynomial.eval₂Hom_monomial
#check MvPolynomial.monomial_eq
#check Polynomial.as_sum_range_C_mul_X_pow
#check Finset.prod_pow_eq_pow_sum

end UniversalVerifier
```
