import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


private def packWeight {m : ℕ} (N : ℕ) (f : Fin m → ℕ) : ℕ :=
  ∑ i, N ^ i.val * f i

private theorem packWeight_succ {m N : ℕ} (f : Fin (m + 1) → ℕ) :
    packWeight N f = f 0 + N * packWeight N (fun i => f i.succ) := by
  unfold packWeight
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem packWeight_inj {m N : ℕ} (hN : 0 < N) (f g : Fin m → ℕ)
    (hf : ∀ i, f i < N) (hg : ∀ i, g i < N)
    (he : packWeight N f = packWeight N g) : f = g := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rw [packWeight_succ, packWeight_succ] at he
    have hh := congrArg (fun k => k % N) he
    have hd := congrArg (fun k => k / N) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0),
      Nat.mod_eq_of_lt (hg 0)] at hh
    simp only [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (hf 0),
      Nat.div_eq_of_lt (hg 0), zero_add] at hd
    have ht := ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hf i.succ) (fun i => hg i.succ) hd
    funext i
    exact Fin.cases hh (fun j => congrFun ht j) i

private noncomputable def orbitMap {m : ℕ} (N : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.X ^ (N ^ i.val))

private theorem orbitMap_monomial {m N : ℕ} (v : Fin m →₀ ℕ) (c : ℂ) :
    orbitMap N (MvPolynomial.monomial v c) =
      Polynomial.C c * Polynomial.X ^ packWeight N v := by
  rw [orbitMap, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [← pow_mul]
  congr 1
  unfold packWeight
  exact?

#check MvPolynomial.le_degreeOf_of_mem_support
#check Polynomial.finset_sum_coeff
#check MvPolynomial.coeff_C
#check Polynomial.derivative_X_pow
#check MvPolynomial.pderiv_X
#check Derivation.leibniz
#check MvPolynomial.algHom_ext



end Problem
