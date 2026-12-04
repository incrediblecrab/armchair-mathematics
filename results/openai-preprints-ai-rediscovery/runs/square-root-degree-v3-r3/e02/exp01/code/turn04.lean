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


-- from e01/library/l00
open Classical in
theorem feedback_coeff_zero {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (s : Finset ι) (h : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  classical
  by_contra hn
  have hm : s ∈ Finset.univ.filter (fun u : Finset ι => fourierCoeff f u ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  exact (not_le_of_gt h) (Finset.le_sup (f := Finset.card) hm)

-- from e01/library/l01
open Classical in
theorem feedback_diagonal_expansion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (z : ℝ) :
    average (fun x => f x * ∏ i, (sign (x i) * z + 1)) =
      ∑ s : Finset ι, fourierCoeff f s * z ^ s.card := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by
    ext s
    simp
  have he (x : Cube ι) :
      ∏ i, (sign (x i) * z + 1) = ∑ s : Finset ι, character s x * z ^ s.card := by
    simp [Finset.prod_add, Finset.prod_mul_distrib, character, hp]
  simp only [he, fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

-- from e01/library/l02
open Classical in
theorem feedback_truncated_response {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (d : ℕ) (hd : fourierDegree f ≤ d) (p : ℝ) :
    (∑ x : Cube ι, f x * ∏ i, (if x i then p else 1 - p)) =
      ∑ s ∈ (Finset.univ : Finset (Finset ι)).filter (fun s => s.card ≤ d),
        fourierCoeff f s * (1 - 2 * p) ^ s.card := by
  classical
  have hk (x : Cube ι) (i : ι) :
      sign (x i) * (1 - 2 * p) + 1 = 2 * (if x i then p else 1 - p) := by
    cases h : x i <;> simp [sign, h] <;> ring
  have hu (x : Cube ι) :
      f x * (∏ i, (sign (x i) * (1 - 2 * p) + 1)) =
        (2 : ℝ) ^ Fintype.card ι * (f x * ∏ i, (if x i then p else 1 - p)) := by
    simp only [hk x, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_fun]
  calc
    _ = average (fun x => f x * ∏ i, (sign (x i) * (1 - 2 * p) + 1)) := by
      unfold average
      simp_rw [hu]
      rw [← Finset.mul_sum, hc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ = ∑ s : Finset ι, fourierCoeff f s * (1 - 2 * p) ^ s.card :=
      feedback_diagonal_expansion f _
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro s _
      by_cases h : s.card ≤ d
      · simp [h]
      · have hz := feedback_coeff_zero f s (lt_of_le_of_lt hd (lt_of_not_ge h))
        simp [h, hz]

-- from e01/library/l03
noncomputable section

def orbitForm (i j d : ℕ) (w z : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1 - a),
    (i.choose a : ℝ) * (j.choose b : ℝ) * w a b * z a b

def quarterOrbitBound (m k d num den : ℕ) : Prop :=
  ∀ z : ℕ → ℕ → ℝ,
    (∀ i : Fin (m + 1), ∀ j : Fin (k + 1),
      0 ≤ orbitForm i j d (fun _ _ => 1) z ∧
        orbitForm i j d (fun _ _ => 1) z ≤ 1) →
    orbitForm m k d (fun a b => 4 ^ (d - (a + b))) z = 4 ^ (d - 1) →
    (den : ℝ) * orbitForm m k d
      (fun a b => ((a : ℝ) - (b : ℝ)) * 4 ^ (d - (a + b))) z ≤
      (num : ℝ) * 4 ^ (d - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem quarterOrbitBounds :
    (∀ k ≤ 10, quarterOrbitBound (10 - k) k 3 293 170) ∧
    (∀ k ≤ 9, quarterOrbitBound (9 - k) k 4 845 464) := by
  constructor <;> intro k hk <;> interval_cases k <;> intro z h e
  all_goals
    norm_num [Fin.forall_fin_succ] at h
    norm_num [orbitForm, Finset.sum_range_succ, Nat.choose] at h e ⊢
    linarith (config := { splitHypotheses := true })

end

noncomputable section

def hlNewton {k : ℕ} (a : Fin k → ℝ) (t : Fin 9) : ℝ :=
  ∑ j, (t.val.choose j.val : ℝ) * a j

def hlMean8 (v : Fin 9 → ℝ) : ℝ :=
  (∑ t, (Nat.choose 8 t.val : ℝ) * v t) / 256

def hlHull (m h p : ℝ) : Prop :=
  ∀ e d : Bool,
    sign e * h + sign d * (m + p) ≤ 2 ∧
    sign e * h + sign d * (3 * m - p) ≤ 6

theorem hlHull_heavy {m h p : ℝ} (hf : hlHull m h p) : h ≤ 2 := by
  have hp := (hf false false).1
  have hn := (hf false true).1
  norm_num [sign] at hp hn
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem hl_shell_dual (a : Fin 6 → ℝ) (b : Fin 4 → ℝ) (c : Fin 2 → ℝ)
    (hf : ∀ t, hlHull (hlNewton a t) (hlNewton b t) (hlNewton c t)) :
    (3 / 2 : ℝ) * (hlMean8 (hlNewton b) / 2) +
      hlMean8 (fun t => (8 - 2 * (t.val : ℝ)) * hlNewton a t) / 2 ≤ 33 / 14 := by
  have e0 := (hf 0 true false).2
  have e1 := (hf 1 false false).2
  have e2 := (hf 2 false false).2
  have e3 := (hf 3 false false).1
  have e4 := hlHull_heavy (hf 4)
  have e5 := (hf 5 false true).1
  have e6 := (hf 6 false true).2
  have e7 := (hf 7 false true).2
  have e8 := (hf 8 true true).2
  norm_num [hlMean8, hlNewton, Fin.sum_univ_succ, Nat.choose, sign] at
    e0 e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  linarith only [e0, e1, e2, e3, e4, e5, e6, e7, e8]

theorem hl_cutoff {A B : ℝ} (ha₀ : 0 ≤ A) (ha₁ : A ≤ 1)
    (hd : (3 / 2 : ℝ) * A + B ≤ 33 / 14) :
    A * Real.sqrt (1 + Real.sqrt 2) + B < 1 + Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hu : Real.sqrt 2 ≤ 115 / 81 := by
    nlinarith [sq_nonneg (Real.sqrt 2 - 115 / 81)]
  have hr : Real.sqrt (1 + Real.sqrt 2) ≤ 14 / 9 := by
    have h := Real.sq_sqrt (show 0 ≤ 1 + Real.sqrt 2 by positivity)
    nlinarith [sq_nonneg (Real.sqrt (1 + Real.sqrt 2) - 14 / 9)]
  have hl : (89 / 63 : ℝ) < Real.sqrt 2 := by
    by_contra! hn
    have h := mul_self_le_mul_self (Real.sqrt_nonneg 2) hn
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hr ha₀]

end



end Problem
