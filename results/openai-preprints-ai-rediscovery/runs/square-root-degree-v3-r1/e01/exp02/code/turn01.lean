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


noncomputable def layerWeight {ι : Type*} [Fintype ι] (x : Cube ι) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => x i = true)).card

noncomputable def levelFunctional {ι : Type*} [Fintype ι]
    (a : ℕ → ℝ) (f : Cube ι → ℝ) : ℝ := by
  classical
  exact ∑ s : Finset ι, a s.card * fourierCoeff f s

theorem levelFunctional_kernel {ι : Type*} [Fintype ι]
    (a : ℕ → ℝ) (f : Cube ι → ℝ) :
    levelFunctional a f = average (fun x => f x * ∑ s : Finset ι, a s.card * character s x) := by
  classical
  unfold levelFunctional fourierCoeff average
  simp_rw [← mul_assoc, mul_comm (a _) (_ : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  ring

#check Finset.sum_powerset
#check Finset.sum_powerset_apply_card
#check Finset.powerset_union
#check Finset.sum_powersetCard
#check Finset.prod_add
#check Finset.prod_add_one
#check Finset.sum_bij'
#check Finset.card_sdiff_of_subset
#check Finset.card_compl
#check Finset.sup_le_iff
#check Finset.le_sup
#check Fintype.card_pi
#check Finset.sum_fiberwise
#check Finset.sum_fiberwise_of_maps_to
#check Finset.univ_filter_card_eq
#check Finset.powersetCard_univ
#check Finset.powersetCard_one
#check Finset.sum_image
#check Finset.univ_eq_attach
#check Finset.sum_powerset_apply_card



end Problem
