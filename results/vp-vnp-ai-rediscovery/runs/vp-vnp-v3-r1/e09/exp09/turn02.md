```lean
open Set Topology

section
variable {X : Type} [TopologicalSpace X] {s : Set X} {x : X}
#find IsConstructible _ ↔ _
#find IsConstructible _ → ∃ _, _
#find IsConstructible _ → IsConstructible _ 
#find IsLocallyClosed _ ↔ _
#find IsGenericPoint _ _ → _ → _ ∈ interior _
#check Set.Finite.induction_on
#check IsGenericPoint.specializes
#check IsGenericPoint.mem_closed_set_iff
#check TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
#check PrimeSpectrum.zeroLocus_bot
end

theorem strata_no_rational_sqrt_X (k : Type) [Field k] :
    ¬ ∃ u : RatFunc k, u ^ 2 = RatFunc.X := by
  rintro ⟨u, h⟩
  have hu : u ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using h.symm)
  rw [pow_two] at h
  have hd := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_mul hu hu, RatFunc.intDegree_X] at hd
  omega

#check add_sq
#check add_sq_char_two
#check CharTwo.add_self_eq_zero
#check Polynomial.C_mul_X_pow_eq_monomial
#check Polynomial.coeff_C_mul_X_pow
#check Polynomial.coeff_C_mul
#check Polynomial.coeff_X_pow
#check Polynomial.coeff_add
#check Polynomial.coeff_one
#check Polynomial.C_pow

example {k : Type} [Field k] [CharP k 2] (u : k) :
    (Polynomial.C u * Polynomial.X + 1)^2 =
      Polynomial.C (u^2) * Polynomial.X^2 + 1 := by
  have h2 : (2 : Polynomial k) = 0 := by simp [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
  simp [add_sq, h2, mul_pow]
```
