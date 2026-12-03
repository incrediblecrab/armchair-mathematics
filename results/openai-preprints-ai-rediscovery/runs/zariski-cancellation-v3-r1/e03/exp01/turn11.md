```lean
open MvPolynomial

private def pj {B : Type*} [CommRing B] (f g : MvPolynomial (Fin 2) B) :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

private def pv {B : Type*} [CommRing B] (p q f : MvPolynomial (Fin 2) B) :=
  p * pderiv 0 f + q * pderiv 1 f

private theorem pj_transport {B : Type*} [CommRing B]
    (p q f g : MvPolynomial (Fin 2) B) :
    pv p q (pj f g) + (pderiv 0 p + pderiv 1 q) * pj f g =
      pj (pv p q f) g + pj f (pv p q g) := by
  simp only [pv, pj, map_sub, map_add, Derivation.leibniz, smul_eq_mul,
    pderiv_comm (1 : Fin 2) 0]
  ring

private theorem pv_cylinder {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (e : Polynomial A ≃ₐ[B] MvPolynomial (Fin 2) B) :
    let D := fun f => e (Polynomial.derivative (e.symm f))
    ∀ f, D f = pv (D (X 0)) (D (X 1)) f := by
  intro D f
  have hc (b : B) : D (C b) = 0 := by
    change e (Polynomial.derivative (e.symm (algebraMap B _ b))) = 0
    rw [AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  have hx (i : Fin 2) : D (X i) = pv (D (X 0)) (D (X 1)) (X i) := by
    fin_cases i
    · change D (X 0) = pv _ _ (X (0 : Fin 2))
      simp [pv, pderiv_X, Pi.single_apply]
    · change D (X 1) = pv _ _ (X (1 : Fin 2))
      simp [pv, pderiv_X, Pi.single_apply]
  have hadd (a b) : D (a + b) = D a + D b := by simp [D]
  have hmul (a b) : D (a * b) = D a * b + a * D b := by
    simp [D, Polynomial.derivative_mul, mul_comm, add_comm]
  induction f using MvPolynomial.induction_on with
  | C b => simp [hc, pv]
  | add a b ha hb => simp [hadd, ha, hb, pv]; ring
  | mul_X a i ha =>
    rw [hmul, ha, hx i]
    simp only [pv, Derivation.leibniz, smul_eq_mul]
    ring

#check Polynomial.natDegree_derivative_lt
#check Polynomial.degree_derivative_lt
#check Polynomial.natDegree_eq_zero
#check Polynomial.eq_C_of_natDegree_eq_zero
#check Polynomial.derivative_eq_zero
#check Polynomial.eq_C_of_derivative_eq_zero
#check Polynomial.C_injective
#check AlgEquiv.ofBijective
#check IsDomain.of_injective
#check Polynomial.CAlgHom
#check AlgHom.rangeRestrict
#check Subalgebra.equivOfEq
```
