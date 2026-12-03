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


theorem jf_sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

theorem jf_kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
        ∏ i ∈ s, (sign (x i) * sign (y i)) := by
          simp [character, Finset.prod_mul_distrib]
    _ = ∏ i : ι, (1 + sign (x i) * sign (y i)) := by
          simp [add_comm (1 : ℝ), Finset.prod_add]
    _ = _ := by
      split_ifs with h
      · subst y
        simp [jf_sign_mul_self, Cube, Fintype.card_pi] <;> norm_num
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! hh
          exact h (funext hh)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

theorem jf_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
    have : Nonempty (Cube ι) := ⟨fun _ => false⟩
    positivity
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
          simp only [fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, jf_kernel]
      simp [mul_ite, hc] <;> field_simp

theorem jf_parseval_pair {ι : Type*} [Fintype ι] (f g : Cube ι → ℝ) :
    (∑ s : Finset ι, fourierCoeff f s * fourierCoeff g s) =
      average (fun x => f x * g x) := by
  classical
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ x : Cube ι, f x * (fourierCoeff g s * character s x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          change ((_⁻¹ * ∑ x, f x * character s x) * fourierCoeff g s) = _
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, jf_inversion] <;> rfl

#check Equiv.sum_comp
#check Function.update_of_ne
#check Finset.prod_erase_mul
#check Finset.abs_sum_le_sum_abs
#check Finset.le_sup



end Problem
