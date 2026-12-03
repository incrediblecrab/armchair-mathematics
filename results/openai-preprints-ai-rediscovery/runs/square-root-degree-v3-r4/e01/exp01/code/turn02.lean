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
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  rw [← hp, cub_kernel]
  by_cases h : x = y
  · subst y
    have h2 (i : ι) : sign (x i) * sign (x i) + 1 = 2 := by
      cases x i <;> norm_num [sign]
    simp [h2]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem cub_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s : Finset ι, fourierCoeff f s * character s x = f x := by
  classical
  let c : ℝ := 2 ^ Fintype.card ι
  have hc : c ≠ 0 := by dsimp [c]; positivity
  calc
    ∑ s : Finset ι, fourierCoeff f s * character s x =
        c⁻¹ * ∑ s : Finset ι, ∑ y, f y * (character s y * character s x) := by
          simp [fourierCoeff, average, c, Cube, Fintype.card_fun, Finset.mul_sum,
            Finset.sum_mul, mul_assoc]
    _ = c⁻¹ * ∑ y, f y * (∑ s : Finset ι, character s y * character s x) := by
          rw [Finset.sum_comm]
          simp [Finset.mul_sum]
    _ = f x := by
          simp only [cub_delta, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          change c⁻¹ * (f x * c) = f x
          field_simp

private def cubPt {ι : Type*} [DecidableEq ι] (b : Bool) (a : Finset ι) : Cube ι :=
  fun i => if i ∈ a then !b else b

private theorem cub_charPt {ι : Type*} [DecidableEq ι] (b : Bool) (s a : Finset ι) :
    character s (cubPt b a) = (sign b) ^ s.card * (-1 : ℝ) ^ (s ∩ a).card := by
  classical
  have h (i : ι) : sign (cubPt b a i) =
      sign b * (if i ∈ a then (-1 : ℝ) else 1) := by
    by_cases hi : i ∈ a <;> cases b <;> simp [cubPt, hi, sign]
  simp only [character, h, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_ite]
  simp [Finset.filter_mem_eq_inter]

private theorem cub_interMap {ι : Type*} [DecidableEq ι] (e : Fin 7 ↪ ι)
    (s : Finset ι) (a : Finset (Fin 7)) :
    ((Finset.univ.filter fun j => e j ∈ s) ∩ a).map e = s ∩ a.map e := by
  ext i
  simp only [Finset.mem_map, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hj, ha⟩, rfl⟩
    exact ⟨hj, j, ha, rfl⟩
  · rintro ⟨hi, j, ha, rfl⟩
    exact ⟨j, ⟨hi, ha⟩, rfl⟩

private theorem cub_high {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hd : fourierDegree f ≤ 3) (s : Finset ι) (hs : ¬ s.card ≤ 3) :
    fourierCoeff f s = 0 := by
  classical
  by_contra hn
  have hm : s ∈ Finset.univ.filter (fun t : Finset ι => fourierCoeff f t ≠ 0) := by
    simp [hn]
  exact hs ((Finset.le_sup (f := Finset.card) hm).trans hd)

private theorem cub_ann {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ)
    (hd : fourierDegree f ≤ 3) (e : Fin 7 ↪ ι) (b : Bool) :
    ∑ a : Finset (Fin 7), (cubW a : ℝ) * f (cubPt b (a.map e)) = 0 := by
  classical
  calc
    _ = ∑ s : Finset ι, ∑ a : Finset (Fin 7), (cubW a : ℝ) *
        (fourierCoeff f s * character s (cubPt b (a.map e))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum, cub_inversion]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      by_cases hs : s.card ≤ 3
      · let t := Finset.univ.filter (fun j => e j ∈ s)
        have hsub : t.map e ⊆ s := by
          intro i hi
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
          exact (Finset.mem_filter.mp hj).2
        have ht : t.card ≤ 3 := by
          simpa using (Finset.card_le_card hsub).trans hs
        have hz : ∑ a : Finset (Fin 7), (cubW a : ℝ) * (-1 : ℝ) ^ (t ∩ a).card = 0 := by
          exact_mod_cast cub_certificate t ht
        have hh (a : Finset (Fin 7)) : (s ∩ a.map e).card = (t ∩ a).card := by
          rw [← cub_interMap, Finset.card_map]
        simp_rw [cub_charPt, hh]
        calc
          _ = (fourierCoeff f s * (sign b) ^ s.card) *
              ∑ a : Finset (Fin 7), (cubW a : ℝ) * (-1 : ℝ) ^ (t ∩ a).card := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
          _ = 0 := by rw [hz, mul_zero]
      · simp [cub_high f hd s hs]

#check Finset.exists_subset_card_eq
#check Finset.equivFinOfCardEq
#check Finset.card_eq_one
#check Finset.sum_subtype
#check Finset.sum_finset_coe
#check Finset.sum_bij'
#check Finset.sum_filter
#check Finset.filter_mem_eq_inter



end Problem
