```lean
namespace GraphShell

open Polynomial

def weight {ι : Type*} [Fintype ι] (x : Cube ι) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

noncomputable def enumerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) : Polynomial ℝ :=
  ∑ x, C (f x) * X ^ weight x

noncomputable def a : Polynomial ℝ := C (1 / 2 : ℝ) * (1 + X)
noncomputable def b : Polynomial ℝ := C (1 / 2 : ℝ) * (1 - X)

private theorem factor_bit (t : Bool) :
    C (sign t) * b + a = if t then (X : Polynomial ℝ) else 1 := by
  have hh : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : Polynomial ℝ) := by
    rw [← map_add]
    norm_num
  cases t <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true,
    map_one, map_neg, one_mul, neg_one_mul, a, b]
  · linear_combination hh
  · linear_combination (X : Polynomial ℝ) * hh

theorem point_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Cube ι) :
    (X : Polynomial ℝ) ^ weight x =
      ∑ s : Finset ι, C (character s x) * b ^ s.card * a ^ (Fintype.card ι - s.card) := by
  calc
    _ = ∏ i, (if x i then (X : Polynomial ℝ) else 1) := by
      rw [Finset.prod_ite]
      simp [weight]
    _ = ∏ i, (C (sign (x i)) * b + a) := by simp_rw [factor_bit]
    _ = _ := by
      rw [Finset.prod_add (fun i => C (sign (x i)) * b) (fun _ => a) Finset.univ,
        Finset.powerset_univ]
      apply Finset.sum_congr rfl
      intro s _
      simp [Finset.prod_mul_distrib, character, Finset.card_sdiff_of_subset]

theorem shell_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ) :
    enumerator f = ∑ s : Finset ι, C (∑ x, f x * character s x) *
      b ^ s.card * a ^ (Fintype.card ι - s.card) := by
  unfold enumerator
  simp_rw [point_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]

theorem shell_divisibility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {d : ℕ} (hd : fourierDegree f ≤ d) :
    (1 + X : Polynomial ℝ) ^ (Fintype.card ι - d) ∣ enumerator f := by
  rw [shell_expansion]
  apply Finset.dvd_sum
  intro s _
  by_cases hs : s.card ≤ d
  · have hp := pow_dvd_pow (1 + X : Polynomial ℝ)
        (show Fintype.card ι - d ≤ Fintype.card ι - s.card by omega)
    have ha : (1 + X : Polynomial ℝ) ^ (Fintype.card ι - s.card) ∣
        a ^ (Fintype.card ι - s.card) := by
      rw [a, mul_pow]
      exact dvd_mul_left _ _
    exact (hp.trans ha).trans (dvd_mul_left _ _)
  · have hz := raw_vanish_above_degree inferInstance f s (lt_of_le_of_lt hd (by omega))
    rw [hz, map_zero, zero_mul, zero_mul]
    exact dvd_zero _

theorem coeff_enumerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (k : ℕ) :
    (enumerator f).coeff k = ∑ x : Cube ι, if weight x = k then f x else 0 := by
  simp only [enumerator, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : weight x = k <;> simp [h, Ne.symm, eq_comm]

end GraphShell
```
