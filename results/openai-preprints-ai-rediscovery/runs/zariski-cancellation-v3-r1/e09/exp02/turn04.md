```lean
namespace FivefoldTests

open Polynomial

theorem cylinder_of_five_coordinates {A : Type} [CommRing A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 6) ℂ) := by
  refine ⟨?_,⟩
  exact (Polynomial.mapAlgEquiv e).trans (MvPolynomial.finSuccEquiv ℂ 5).symm

private theorem pole_coeff {K : Type*} [CommRing K] (n : ℕ) (f : Polynomial K) :
    ((X : Polynomial K) ^ (n + 1) * f).coeff n = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (X : Polynomial K) (n + 1), mul_assoc]
    simpa using ih

abbrev Plane := Polynomial (Polynomial ℂ)

-- With outer variable b and inner variable a, this separates 1/(ab)
-- from the sum of functions on D(a) and D(b) after clearing denominators.
theorem cleared_mixed_pole (m n : ℕ) (f g : Plane) :
    C ((X : Polynomial ℂ) ^ m) * X ^ n ≠
      C ((X : Polynomial ℂ) ^ (m + 1)) * f + X ^ (n + 1) * g := by
  intro h
  have he := congrArg (fun z : Plane => (z.coeff n).coeff m) h
  simpa [coeff_C_mul, pole_coeff] using he

end FivefoldTests
```
