```lean
namespace PrimeBlock

open Finset

variable {ι R : Type*} [DecidableEq ι] [CommSemiring R]

def selection (P A : Finset ι) (f g : ι → R) : R :=
  ∏ p ∈ P, if p ∈ A then g p else f p

theorem sum_selection (P : Finset ι) (f g : ι → R) :
    (∑ A ∈ P.powerset, selection P A f g) = ∏ p ∈ P, (f p + g p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [selection]
  | @insert p P hp ih =>
    have h₀ (A : Finset ι) (hA : A ∈ P.powerset) :
        selection (insert p P) A f g = f p * selection P A f g := by
      have h : p ∉ A := fun ha => hp (Finset.mem_powerset.mp hA ha)
      simp [selection, hp, h]
    have h₁ (A : Finset ι) :
        selection (insert p P) (insert p A) f g = g p * selection P A f g := by
      simp only [selection, Finset.prod_insert hp, Finset.mem_insert_self, if_true]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      have hqp : q ≠ p := fun he => hp (he ▸ hq)
      simp [hqp]
    have e₀ :
        (∑ A ∈ P.powerset, selection (insert p P) A f g) =
          f p * ∏ q ∈ P, (f q + g q) := by
      rw [← ih, Finset.mul_sum]
      exact Finset.sum_congr rfl h₀
    have e₁ :
        (∑ A ∈ P.powerset, selection (insert p P) (insert p A) f g) =
          g p * ∏ q ∈ P, (f q + g q) := by
      rw [← ih, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun A _ => h₁ A)
    rw [Finset.prod_insert hp, add_mul]
    first
    | rw [Finset.sum_powerset_insert hp, e₀, e₁]
    | rw [Finset.sum_powerset_insert hp, e₀, e₁, add_comm]
    | rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, e₀, e₁] <;> aesop

theorem pair_expansion (P : Finset ι) (l r c : ι → R) :
    (∑ A ∈ P.powerset, ∑ B ∈ P.powerset,
      ∏ p ∈ P, if p ∈ B then (if p ∈ A then c p else r p)
                        else (if p ∈ A then l p else 1)) =
    ∏ p ∈ P, (1 + l p + r p + c p) := by
  classical
  calc
    _ = ∑ A ∈ P.powerset, selection P A (fun p => 1 + r p) (fun p => l p + c p) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [sum_selection P (fun p => if p ∈ A then l p else 1)
        (fun p => if p ∈ A then c p else r p)] <;> try rfl
      apply Finset.prod_congr rfl
      intro p _
      by_cases h : p ∈ A <;> simp [h]
    _ = _ := by
      rw [sum_selection]
      apply Finset.prod_congr rfl
      intro p _
      ring

theorem common_weight {p : ℂ} (hp : p ≠ 0) (α β : ℂ) :
    p ^ (1 + α + β) / (p ^ (1 + β) * p ^ (1 + α)) = 1 / p := by
  rw [← Complex.cpow_add _ _ hp]
  have e : (1 + β) + (1 + α) = (1 + α + β) + 1 := by ring
  rw [e, Complex.cpow_add _ _ hp, Complex.cpow_one]
  field_simp [Complex.cpow_ne_zero hp]

#check Finset.prod_add
#check Finset.sum_powerset_insert
#check Finset.prod_ite
#check Finset.prod_sdiff
#check Polynomial.coeff_monomial
#check Polynomial.coeff_natDegree
#check Polynomial.coeff_sum

end PrimeBlock
```
