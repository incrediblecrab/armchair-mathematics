import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


#check Finset.prod_one_add
#check Finset.prod_add
#check Fintype.prod_sum
#check Fintype.card_fun
#check Finset.prod_ite
#check Finset.filter_card_add_filter_neg_card_eq_card
#check Finset.sum_mul
#check Finset.mul_sum
#check Fintype.sum_bool
#check Finset.le_sup
#check Finset.sum_eq_zero
#check Finset.sum_comm
#check Finset.sum_ite_irrel
#check abs_le
#check mul_le_abs
#check Finset.sum_ite_eq'
#check Finset.sum_filter
#check Finset.sum_fiberwise_of_maps_to

private noncomputable def biasGate {n : ℕ} (t : ℝ) (x : Cube (Fin n)) : ℝ :=
  ∏ i, (1 + t * sign (x i))

private theorem biasGate_expand {n : ℕ} (t : ℝ) (x : Cube (Fin n)) :
    biasGate t x = ∑ s : Finset (Fin n), t ^ s.card * character s x := by
  classical
  unfold biasGate character
  simp [Finset.prod_one_add, Finset.prod_mul_distrib]

private theorem biasGate_pair {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℝ) :
    average (fun x => f x * biasGate t x) =
      ∑ s : Finset (Fin n), t ^ s.card * fourierCoeff f s := by
  classical
  simp only [biasGate_expand, fourierCoeff, average, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  ring_nf



end Problem
