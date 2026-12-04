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

theorem tag_coeff (p : R) (n : ℕ) :
    tag w ((tag w p).coeff n) = Polynomial.C ((tag w p).coeff n) * Polynomial.X ^ n := by
  classical
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    rw [tag_C]
    cases n with
    | zero => simp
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

private theorem monomial_degree (x : R) (n : ℕ) (hx : x ≠ 0) :
    (Polynomial.C x * Polynomial.X ^ n).degree = (n : WithBot ℕ) := by
  have hC : Polynomial.C x ≠ (0 : R[X]) := by simpa using hx
  rw [Polynomial.degree_eq_natDegree (mul_ne_zero hC (pow_ne_zero _ Polynomial.X_ne_zero)),
    Polynomial.natDegree_C_mul_X_pow _ _ hx]

theorem lower_representative_iff (F p : R) (n : ℕ)
    (hp : (tag w p).degree ≤ (n : WithBot ℕ)) :
    (∃ r : R, F ∣ p - r ∧ (tag w r).degree < (n : WithBot ℕ)) ↔
      (tag w F).leadingCoeff ∣ (tag w p).coeff n := by
  classical
  by_cases hlt : (tag w p).degree < (n : WithBot ℕ)
  · constructor
    · intro _
      rw [Polynomial.coeff_eq_zero_of_degree_lt hlt]
      exact dvd_zero _
    · intro _
      exact ⟨p, by simp, hlt⟩
  have he := le_antisymm hp (le_of_not_gt hlt)
  have hp0 : tag w p ≠ 0 := by
    intro hz
    simp [hz] at he
  have hn : (tag w p).natDegree = n := by
    rw [Polynomial.degree_eq_natDegree hp0] at he
    exact_mod_cast he
  have hcoeff : (tag w p).coeff n = (tag w p).leadingCoeff := by
    rw [← hn, Polynomial.coeff_natDegree]
  have hc : (tag w p).coeff n ≠ 0 := hcoeff ▸ Polynomial.leadingCoeff_ne_zero.mpr hp0
  constructor
  · rintro ⟨r, ⟨q, hq⟩, hr⟩
    have hr' : (-(tag w r)).degree < (tag w p).degree := by simpa only [Polynomial.degree_neg, he] using hr
    have hl : (tag w (p - r)).leadingCoeff = (tag w p).leadingCoeff := by
      rw [map_sub, sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hr']
    have hh := congrArg (fun t : R => (tag w t).leadingCoeff) hq
    change (tag w (p - r)).leadingCoeff = (tag w (F * q)).leadingCoeff at hh
    rw [hl, map_mul, Polynomial.leadingCoeff_mul] at hh
    exact ⟨(tag w q).leadingCoeff, hcoeff.trans hh⟩
  · rintro ⟨q, hq⟩
    let H : R := (tag w F).leadingCoeff
    have hH : H ≠ 0 := by
      intro hz
      change (tag w p).coeff n = H * q at hq
      exact hc (by simpa only [hz, zero_mul] using hq)
    have hF : tag w F ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hH
    have ht : Polynomial.C ((tag w p).coeff n) * Polynomial.X ^ n = tag w H * tag w q := by
      rw [← tag_coeff w p n]
      exact (congrArg (tag w) hq).trans (map_mul (tag w) H q)
    have htag : tag w H = Polynomial.C H * Polynomial.X ^ (tag w F).natDegree :=
      tag_leadingCoeff w F
    have hdH : (tag w H).degree = (tag w F).degree := by
      rw [htag, monomial_degree _ _ hH, Polynomial.degree_eq_natDegree hF]
    have hlH : (tag w H).leadingCoeff = H := by
      rw [htag, Polynomial.leadingCoeff_C_mul_X_pow]
    have hd : (tag w (F * q)).degree = (n : WithBot ℕ) := calc
      _ = (tag w F).degree + (tag w q).degree := by rw [map_mul, Polynomial.degree_mul]
      _ = (tag w H * tag w q).degree := by rw [Polynomial.degree_mul, hdH]
      _ = _ := by rw [← ht, monomial_degree _ _ hc]
    have hl := congrArg Polynomial.leadingCoeff ht
    rw [Polynomial.leadingCoeff_C_mul_X_pow, Polynomial.leadingCoeff_mul, hlH, hcoeff] at hl
    have hsame : (tag w p).leadingCoeff = (tag w (F*q)).leadingCoeff := by
      rw [map_mul, Polynomial.leadingCoeff_mul]
      exact hl
    refine ⟨p - F*q, ?_, ?_⟩
    · simpa only [sub_sub_cancel] using (dvd_mul_right F q)
    · rw [map_sub, ← he]
      exact Polynomial.degree_sub_lt (he.trans hd.symm) hp0 hsame

end WeightedSymbol
```
