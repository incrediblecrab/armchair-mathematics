```lean
namespace GraphShell

open Polynomial

def weight {ι : Type*} [Fintype ι] (x : Cube ι) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

noncomputable def enumerator {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) :
    Polynomial ℝ := by
  classical
  exact ∑ x, C (f x) * X ^ weight x

private noncomputable def a : Polynomial ℝ := C (1 / 2 : ℝ) * (1 + X)
private noncomputable def b : Polynomial ℝ := C (1 / 2 : ℝ) * (1 - X)

private theorem factor_bit (t : Bool) :
    C (sign t) * b + a = if t then (X : Polynomial ℝ) else 1 := by
  have hh : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : Polynomial ℝ) := by
    rw [← map_add]
    norm_num
  cases t <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true,
    map_one, map_neg, one_mul, neg_one_mul, a, b] <;> linear_combination
    (norm := ring) (if ‹Bool› then (X : Polynomial ℝ) else 1) * hh

#check Finset.prod_add
#check Finset.prod_ite
#check Finset.prod_const
#check Finset.card_sdiff_of_subset
#check Finset.sum_dvd
#check Finset.dvd_sum
#check Finset.sum_subset
#check Finset.sum_powerset
#check Finset.powerset_univ
#check Finset.prod_filter
#check Polynomial.C_prod
#check Polynomial.C_sum
#check Polynomial.coeff_X_pow
#check dvd_pow_self
#check pow_dvd_pow

end GraphShell
```
