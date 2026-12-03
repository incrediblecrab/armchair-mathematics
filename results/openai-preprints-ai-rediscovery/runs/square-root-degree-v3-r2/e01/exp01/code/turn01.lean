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


private theorem sg_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem char_kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  calc
    _ = ∏ i, (sign (x i) * sign (y i) + 1) := by
      simp [Finset.prod_add, character, ← Finset.prod_mul_distrib]
    _ = _ := by
      split_ifs with h
      · subst y
        simp [sg_mul_self, one_add_one_eq_two]
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! h'
          exact h (funext h')
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem fourier_expand {ι : Type*} [Fintype ι]
    (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y : Cube ι, f y * ∑ s : Finset ι, character s y * character s x := by
      unfold fourierCoeff average
      simp_rw [mul_assoc, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      simp [char_kernel, Cube, Fintype.card_fun, Fintype.card_bool]

private def flipCorner {ι : Type*} [DecidableEq ι] (b : Bool) (u : Finset ι) :
    Cube ι := fun i => if i ∈ u then !b else b

private theorem flip_char {ι : Type*} [DecidableEq ι] (s u : Finset ι) (b : Bool) :
    character s (flipCorner b u) =
      character s (fun _ => b) * (-1 : ℝ) ^ (s ∩ u).card := by
  induction s using Finset.induction_on with
  | empty => simp [character]
  | @insert a s ha ih =>
    by_cases h : a ∈ u
    · have hnot : a ∉ s ∩ u := by simp [ha]
      rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem hnot, pow_succ]
      simp only [character, Finset.prod_insert ha] at ih ⊢
      rw [ih]
      cases b <;> simp [flipCorner, h, sign] <;> ring
    · rw [Finset.insert_inter_of_notMem h]
      simp only [character, Finset.prod_insert ha] at ih ⊢
      rw [ih]
      simp [flipCorner, h, mul_assoc]

#check Finset.map_preimage
#check Finset.card_preimage_le
#check Finset.filter_map
#check Finset.card_map
#check Finset.exists_subset_card_eq
#check Finset.equivFin
#check Finset.sum_boole
#check Finset.prod_add
#check Finset.powerset_univ



end Problem
