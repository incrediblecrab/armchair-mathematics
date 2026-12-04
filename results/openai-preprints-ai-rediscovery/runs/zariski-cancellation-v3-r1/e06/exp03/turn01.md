```lean
open MvPolynomial

namespace Multisection

theorem triangular_surjective {n : ℕ}
    (F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (h : ∀ i, F (X i) - X i ∈ Algebra.adjoin ℂ
      ((fun j : Fin n => (X j : MvPolynomial (Fin n) ℂ)) '' {j | j < i})) :
    Function.Surjective F := by
  have hx (i : Fin n) : X i ∈ F.range := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hs : Algebra.adjoin ℂ
          ((fun j : Fin n => (X j : MvPolynomial (Fin n) ℂ)) '' {j | j < i})
          ≤ F.range := by
        apply Algebra.adjoin_le
        rintro _ ⟨j, hj, rfl⟩
        exact ih j hj
      have hi := F.range.sub_mem (show F (X i) ∈ F.range from ⟨_, rfl⟩) (hs (h i))
      simpa only [sub_sub_cancel] using hi
  intro p
  change p ∈ F.range
  induction p using MvPolynomial.induction_on with
  | C c => exact F.range.algebraMap_mem c
  | add p q hp hq => exact F.range.add_mem hp hq
  | mul_X p i hp => exact F.range.mul_mem hp (hx i)

example {n : ℕ}
    (F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (h : Function.Surjective F) : Function.Injective F := by
  change Function.Injective F.toRingHom
  have hs : Function.Surjective F.toRingHom := h
  exact?

#check QuadraticAlgebra
#check QuadraticAlgebra.mk
#check QuadraticAlgebra.omega
#check QuadraticAlgebra.lift
#check QuadraticAlgebra.liftEquiv
#check QuadraticAlgebra.ext
#check QuadraticAlgebra.algebraMap_eq
#check QuadraticAlgebra.mul_re
#check QuadraticAlgebra.mul_im
#check QuadraticAlgebra.star_mk
#check MvPolynomial.irreducible_X
#check MvPolynomial.X_dvd_iff
#check MvPolynomial.finSuccEquiv
#check Polynomial.expand
#check Polynomial.coeff_expand
#check Polynomial.expand_injective
#check Polynomial.coeff_comp_neg_X
#check Polynomial.aeval_def
#check AlgEquiv.ofBijective
#check AdjoinRoot.modByMonicHom
#check AdjoinRoot.equiv
#check Polynomial.Monic.not_dvd_of_natDegree_lt
end Multisection
```
