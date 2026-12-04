```lean
namespace WeightedSymbol

open scoped Polynomial
open MvPolynomial

variable {k ι : Type*} [Field k]
local notation "R" => MvPolynomial ι k

noncomputable def tag (w : ι → ℕ) : R →ₐ[k] R[X] :=
  MvPolynomial.aeval (fun j => Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ w j)

variable (w : ι → ℕ)

theorem tag_X (j : ι) :
    tag (k := k) w (MvPolynomial.X j) =
      Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ w j :=
  MvPolynomial.aeval_X _ _

theorem tag_C (c : k) :
    tag (ι := ι) w (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
  (tag w).commutes c

theorem tag_eval_one (p : R) : (tag w p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [tag_C, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, tag_X, Polynomial.eval_mul, hp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]

theorem tag_ne_zero {p : R} (hp : p ≠ 0) : tag w p ≠ 0 := by
  intro h
  exact hp (by rw [← tag_eval_one w p, h, Polynomial.eval_zero])

theorem tag_coeff (p : R) (n : ℕ) :
    tag w ((tag w p).coeff n) = Polynomial.C ((tag w p).coeff n) * Polynomial.X ^ n := by
  classical
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    rw [tag_C]
    cases n with
    | zero => simp [tag_C]
    | succ n => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, add_mul]
  | mul_X p j hp =>
    rw [map_mul, tag_X, ← mul_assoc, Polynomial.coeff_mul_X_pow']
    split_ifs with hn
    · rw [Polynomial.coeff_mul_C, map_mul, hp, tag_X]
      rw [show n = (n - w j) + w j from (Nat.sub_add_cancel hn).symm] at ⊢
      simp only [Nat.add_sub_cancel, pow_add, map_mul]
      ring
    · simp

theorem tag_leadingCoeff (p : R) :
    tag w (tag w p).leadingCoeff =
      Polynomial.C (tag w p).leadingCoeff * Polynomial.X ^ (tag w p).natDegree := by
  simpa only [Polynomial.coeff_natDegree] using tag_coeff w p (tag w p).natDegree

end WeightedSymbol

#check Polynomial.coeff_mul_X_pow'
#check Polynomial.natDegree_C_mul_X_pow
#check Polynomial.leadingCoeff_C_mul_X_pow
#check Polynomial.degree_sub_lt
#check Polynomial.degree_sub_lt_left
#check Polynomial.degree_eq_natDegree
#check Polynomial.natDegree_eq_of_degree_eq
#check Polynomial.leadingCoeff_add_of_degree_lt
#check Polynomial.degree_add_eq_left_of_degree_lt
#check Polynomial.degree_add_eq_right_of_degree_lt
```
