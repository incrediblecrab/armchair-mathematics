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

def hlRow8 : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (30, -10, -10, 30)
  | 1 => (30, 10, -10, 30)
  | 2 => (15, 5, -5, 15)
  | 3 => (10, 10, 10, 10)
  | 4 => (0, 2, 0, 2)
  | 5 => (-10, 10, -10, 10)
  | 6 => (-15, 5, 5, 15)
  | 7 => (-30, 10, 10, 30)
  | 8 => (-30, -10, 10, 30)
  | _ => (0, 0, 0, 0)

def hlDot8 (t : ℕ) (m h p : ℝ) : ℝ :=
  (hlRow8 t).1 * m + (hlRow8 t).2.1 * h + (hlRow8 t).2.2.1 * p

theorem hl_row8_point (m h p : ℝ)
    (hf : ∀ e d : Bool, sign e * (2*h) + sign d * (2*m+2*p) ≤ 2 ∧
                         sign e * (2*h) + sign d * (3*(2*m)-2*p) ≤ 6)
    (t : ℕ) (ht : t < 9) :
    hlDot8 t m h p ≤ (hlRow8 t).2.2.2 := by
  have a := hf false false
  have b := hf false true
  have c := hf true false
  have d := hf true true
  norm_num [sign] at a b c d
  interval_cases t <;> norm_num [hlDot8, hlRow8] <;> linarith (config := {splitHypotheses := true})

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem hl_cert8_transform (v l : ℕ → ℝ)
    (hd : ∀ z : ℝ, (∑ t ∈ Finset.range 9, v t * ((1-z)^t * (1+z)^(8-t))) =
      (2:ℝ)^8 * ∑ t ∈ Finset.range 9, l t * z^t) :
    (∑ t ∈ Finset.range 9, (hlRow8 t).1 * v t) = 1120*l 1 - 160*l 7 ∧
    (∑ t ∈ Finset.range 9, (hlRow8 t).2.1 * v t) = 1680*l 0 - 48*l 4 - 880*l 8 ∧
    (∑ t ∈ Finset.range 9, (hlRow8 t).2.2.1 * v t) = -160*l 3 + 160*l 5 - 320*l 7 := by
  have n4 := hd (-4)
  have n3 := hd (-3)
  have n2 := hd (-2)
  have n1 := hd (-1)
  have z0 := hd 0
  have p1 := hd 1
  have p2 := hd 2
  have p3 := hd 3
  have p4 := hd 4
  norm_num [hlRow8, Finset.sum_range_succ] at n4 n3 n2 n1 z0 p1 p2 p3 p4 ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (253*n4 - 2694*n3 + 14126*n2 - 56462*n1 + 56462*p1 - 14126*p2 + 2694*p3 - 253*p4) / 16128
  · linear_combination (-101*n4 + 1228*n3 - 7868*n2 + 22036*n1 + 2086210*z0 + 22036*p1 - 7868*p2 + 1228*p3 - 101*p4) / 322560
  · linear_combination (65*n4 - 642*n3 + 2758*n2 - 3850*n1 + 3850*p1 - 2758*p2 + 642*p3 - 65*p4) / 16128

end



end Problem
