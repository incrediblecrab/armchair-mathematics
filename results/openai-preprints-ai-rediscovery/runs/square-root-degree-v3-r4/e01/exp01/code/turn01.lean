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


set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def cubW (a : Finset (Fin 7)) : ℤ :=
  match a.card with
  | 0 => 36
  | 1 => -15
  | 2 => 4
  | 5 => -1
  | 7 => 6
  | _ => 0

private def cubLo (a : Finset (Fin 7)) : ℤ :=
  if a.card ≤ 1 then |cubW a| else -|cubW a|

private theorem cub_certificate :
    ∀ t : Finset (Fin 7), t.card ≤ 3 →
      ∑ a : Finset (Fin 7), cubW a * (-1 : ℤ) ^ (t ∩ a).card = 0 := by
  decide

private theorem cub_margin : ∑ a : Finset (Fin 7), cubLo a = 30 := by
  decide

private theorem cub_kernel {ι : Type*} (a : Finset ι) (x y : Cube ι) :
    ∑ s ∈ a.powerset, character s x * character s y =
      ∏ i ∈ a, (sign (x i) * sign (y i) + 1) := by
  classical
  rw [Finset.prod_add]
  simp [character, Finset.prod_mul_distrib]

private theorem cub_delta {ι : Type*} [Fintype ι] (x y : Cube ι) :
    ∑ s : Finset ι, character s x * character s y =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  rw [← hp, cub_kernel]
  by_cases h : x = y
  · subst y
    have h2 (i : ι) : sign (x i) * sign (x i) + 1 = 2 := by
      cases x i <;> norm_num [sign]
    simp [h2, Cube, Fintype.card_fun]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem cub_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s : Finset ι, fourierCoeff f s * character s x = f x := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by simp [c, Cube, Fintype.card_fun]
  calc
    ∑ s : Finset ι, fourierCoeff f s * character s x =
        c⁻¹ * ∑ s : Finset ι, ∑ y, f y * (character s y * character s x) := by
          simp [fourierCoeff, average, c, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = c⁻¹ * ∑ y, f y * (∑ s : Finset ι, character s y * character s x) := by
          rw [Finset.sum_comm]
          simp [Finset.mul_sum]
    _ = f x := by
          simp only [cub_delta, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          change c⁻¹ * (f x * c) = f x
          field_simp



end Problem
