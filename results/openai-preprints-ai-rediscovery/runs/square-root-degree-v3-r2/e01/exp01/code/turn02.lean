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
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp [char_kernel, Cube, Fintype.card_bool]
      field_simp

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
      cases b <;> simp [flipCorner, h, sign]
    · rw [Finset.insert_inter_of_notMem h]
      simp only [character, Finset.prod_insert ha] at ih ⊢
      rw [ih]
      simp [flipCorner, h, mul_assoc]

private def w7 : ℕ → ℤ
  | 0 => 36
  | 1 => -15
  | 2 => 4
  | 5 => -1
  | 7 => 6
  | _ => 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem w7_cert : ∀ t : Finset (Fin 7), t.card ≤ 3 →
    (∑ u : Finset (Fin 7), w7 u.card * (-1 : ℤ) ^ (t ∩ u).card) = 0 := by
  decide +kernel

private def lo7 (k : ℕ) : ℤ :=
  if k = 0 then 36 else if k = 1 then 15 else -|w7 k|

set_option maxRecDepth 20000 in
private theorem lo7_sum : (∑ u : Finset (Fin 7), lo7 u.card) = 30 := by
  decide +kernel

private theorem seven_char {ι : Type*} [DecidableEq ι] (e : Fin 7 ↪ ι)
    (b : Bool) (s : Finset ι) (hs : s.card ≤ 3) :
    (∑ u : Finset (Fin 7), (w7 u.card : ℝ) *
      character s (flipCorner b (u.map e))) = 0 := by
  let t := Finset.univ.filter (fun j : Fin 7 => e j ∈ s)
  have ht : t.card ≤ s.card := by
    rw [← Finset.card_map (f := e) (s := t)]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hj).2
  have inter_map (u : Finset (Fin 7)) : s ∩ u.map e = (t ∩ u).map e := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_map, t, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, j, hj, rfl⟩
      exact ⟨j, ⟨hi, hj⟩, rfl⟩
    · rintro ⟨j, ⟨hi, hj⟩, rfl⟩
      exact ⟨hi, j, hj, rfl⟩
  have he : (∑ u : Finset (Fin 7), (w7 u.card : ℝ) *
      (-1 : ℝ) ^ (t ∩ u).card) = 0 := by
    exact_mod_cast w7_cert t (ht.trans hs)
  simp_rw [flip_char, inter_map, Finset.card_map]
  calc
    _ = (∑ u : Finset (Fin 7), (w7 u.card : ℝ) *
        (-1 : ℝ) ^ (t ∩ u).card) * character s (fun _ => b) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = 0 := by rw [he, zero_mul]

private theorem seven_vanish {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 7 ↪ ι) (b : Bool) (f : Cube ι → ℝ) (hd : fourierDegree f ≤ 3) :
    (∑ u : Finset (Fin 7), (w7 u.card : ℝ) * f (flipCorner b (u.map e))) = 0 := by
  classical
  calc
    _ = ∑ u : Finset (Fin 7), (w7 u.card : ℝ) * ∑ s : Finset ι,
        fourierCoeff f s * character s (flipCorner b (u.map e)) := by
      simp_rw [fourier_expand]
    _ = ∑ s : Finset ι, fourierCoeff f s * ∑ u : Finset (Fin 7),
        (w7 u.card : ℝ) * character s (flipCorner b (u.map e)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      by_cases h : fourierCoeff f s = 0
      · simp [h]
      · have hs : s.card ≤ fourierDegree f := by
          unfold fourierDegree
          exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [seven_char e b s (hs.trans hd), mul_zero]

#check Finset.card_eq_one
#check Finset.equivFinOfCardEq
#check Finset.coeEmb
#check Finset.sum_sub_distrib
#check Finset.sum_ite_mem
#check Finset.sum_singleton
#check Finset.sum_bij'



end Problem
