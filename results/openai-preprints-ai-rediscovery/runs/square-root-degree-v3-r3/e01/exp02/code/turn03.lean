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


open Polynomial

private def layerWeight {n : ℕ} (x : Cube (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

private noncomputable def layerKernel (n j : ℕ) : ℝ[X] :=
  (1 - X) ^ j * (1 + X) ^ (n - j)

private noncomputable def layerPoly {n : ℕ} (f : Cube (Fin n) → ℝ) : ℝ[X] := by
  classical
  exact ∑ x, C (f x) * X ^ layerWeight x

private theorem layer_expansion {n : ℕ} (x : Cube (Fin n)) :
    (C (2 : ℝ)) ^ n * X ^ layerWeight x =
      ∑ s : Finset (Fin n), layerKernel n s.card * C (character s x) := by
  classical
  have he (i : Fin n) :
      (1 - X) * C (sign (x i)) + (1 + X) =
        C (2 : ℝ) * (if x i = true then X else 1) := by
    cases h : x i <;> simp [sign] <;> ring
  calc
    _ = ∏ i, ((1 - X) * C (sign (x i)) + (1 + X)) := by
      simp_rw [he]
      simp [Finset.prod_mul_distrib, Finset.prod_ite, layerWeight]
    _ = _ := by
      rw [Finset.prod_add]
      simp [Finset.prod_mul_distrib, layerKernel, character,
        Finset.card_sdiff_of_subset, mul_right_comm]

private theorem layer_fourier {n : ℕ} (f : Cube (Fin n) → ℝ) :
    layerPoly f = ∑ s : Finset (Fin n), C (fourierCoeff f s) * layerKernel n s.card := by
  classical
  have hc (s : Finset (Fin n)) :
      (C (2 : ℝ)) ^ n * C (fourierCoeff f s) =
        ∑ x, C (f x) * C (character s x) := by
    have h : (2 : ℝ)^n * fourierCoeff f s = ∑ x, f x * character s x := by
      simp [fourierCoeff, average, Cube, Fintype.card_fun, ← mul_assoc]
    simpa using congrArg (fun r : ℝ => C r) h
  apply mul_left_cancel₀ (a := (C (2 : ℝ)) ^ n) (by simp)
  unfold layerPoly
  calc
    _ = ∑ x, C (f x) * ((C (2 : ℝ)) ^ n * X ^ layerWeight x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = ∑ s : Finset (Fin n), (∑ x, C (f x) * C (character s x)) *
        layerKernel n s.card := by
      simp_rw [layer_expansion, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun x _ => by ring))
    _ = _ := by simp_rw [← hc, mul_assoc, ← Finset.mul_sum]

private theorem layer_singletons {n : ℕ} (f : Cube (Fin n) → ℝ) :
    (∑ s : Finset (Fin n), if s.card = 1 then fourierCoeff f s else 0) =
      singletonSum f := by
  classical
  have h (s : Finset (Fin n)) : (if s.card = 1 then fourierCoeff f s else 0) =
      ∑ i : Fin n, if {i} = s then fourierCoeff f s else 0 := by
    by_cases hs : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      simp
    · have hne (i : Fin n) : ({i} : Finset (Fin n)) ≠ s := by
        intro he
        exact hs (by rw [← he]; simp)
      simp [hs, hne]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [singletonSum]

#check Polynomial.lcoeff
#check Polynomial.coeff_C_mul
#check Polynomial.finset_sum_coeff
#check Polynomial.coeff_X_add_one_pow
#check Polynomial.coeff_X_pow
#check Polynomial.coeff_add
#check Fintype.prod_sum
#check Finset.abs_sum_le_sum_abs
#check Polynomial.smul_eq_C_mul
#check Finset.le_sup



end Problem
