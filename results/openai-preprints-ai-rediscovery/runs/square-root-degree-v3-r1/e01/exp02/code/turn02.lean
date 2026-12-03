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


noncomputable def layerWeight {n : ℕ} (x : Cube (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

noncomputable def layerTotal {n : ℕ} (f : Cube (Fin n) → ℝ) (j : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => layerWeight x = j), f x

noncomputable def levelTotal {n : ℕ} (f : Cube (Fin n) → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = k), fourierCoeff f s

theorem levelTotal_one {n : ℕ} (f : Cube (Fin n) → ℝ) :
    levelTotal f 1 = singletonSum f := by
  classical
  simp [levelTotal, Finset.univ_filter_card_eq, Finset.powersetCard_one, singletonSum]

theorem levelTotal_zero_of_lt {n k : ℕ} (f : Cube (Fin n) → ℝ)
    (hk : fourierDegree f < k) : levelTotal f k = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro s hs
  by_contra hn
  have hm : s ∈ Finset.univ.filter (fun s : Finset (Fin n) => fourierCoeff f s ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  have hle : s.card ≤ fourierDegree f := Finset.le_sup hm
  have he := (Finset.mem_filter.mp hs).2
  omega

theorem layer_kernel {n : ℕ} (x : Cube (Fin n)) (t : ℝ) :
    ∑ s : Finset (Fin n), character s x * ((1-t)^s.card * (1+t)^(n-s.card)) =
      (2:ℝ)^n * t^(layerWeight x) := by
  classical
  have hsum :
      ∑ s : Finset (Fin n), character s x * ((1-t)^s.card * (1+t)^(n-s.card)) =
        ∏ i, (sign (x i) * (1-t) + (1+t)) := by
    rw [Finset.prod_add]
    simp only [Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro s hs
    simp [character, Finset.prod_mul_distrib,
      Finset.card_sdiff_of_subset (Finset.subset_univ s), mul_assoc]
  rw [hsum]
  have hp (i : Fin n) : sign (x i) * (1-t) + (1+t) =
      2 * (if x i = true then t else 1) := by
    cases h : x i <;> simp [sign, h] <;> ring
  simp_rw [hp]
  rw [Finset.prod_mul_distrib]
  simp [← Finset.prod_filter, layerWeight]

theorem layer_regroup {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℝ) :
    ∑ j ∈ Finset.range (n+1), layerTotal f j * t^j =
      ∑ x, f x * t^(layerWeight x) := by
  classical
  have hb (x : Cube (Fin n)) (_ : x ∈ Finset.univ) : layerWeight x ∈ Finset.range (n+1) := by
    have h := Finset.card_le_card (Finset.filter_subset (fun i => x i = true) Finset.univ)
    simpa [layerWeight, Finset.mem_range, Nat.lt_succ_iff] using h
  rw [← Finset.sum_fiberwise_of_maps_to hb (fun x => f x * t^(layerWeight x))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [layerTotal, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

theorem level_regroup {n : ℕ} (f : Cube (Fin n) → ℝ) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n+1), levelTotal f k * a k =
      ∑ s : Finset (Fin n), fourierCoeff f s * a s.card := by
  classical
  have hb (s : Finset (Fin n)) (_ : s ∈ Finset.univ) : s.card ∈ Finset.range (n+1) := by
    simpa [Finset.mem_range, Nat.lt_succ_iff] using s.card_le_univ
  rw [← Finset.sum_fiberwise_of_maps_to hb (fun s => fourierCoeff f s * a s.card)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [levelTotal, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_filter.mp hs).2]

theorem layer_transform {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℝ) :
    ∑ j ∈ Finset.range (n+1), layerTotal f j * t^j =
      ∑ k ∈ Finset.range (n+1), levelTotal f k * ((1-t)^k * (1+t)^(n-k)) := by
  classical
  rw [layer_regroup, level_regroup f (fun k => (1-t)^k * (1+t)^(n-k))]
  symm
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) = 2^n := by simp [Cube, Fintype.card_pi]
  calc
    _ = ∑ s : Finset (Fin n), ∑ x : Cube (Fin n),
        ((2:ℝ)^n)⁻¹ * f x * (character s x * ((1-t)^s.card * (1+t)^(n-s.card))) := by
      apply Finset.sum_congr rfl
      intro s hs
      unfold fourierCoeff average
      rw [hc, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.mul_sum, layer_kernel]
      field_simp

#check Finset.coe_sort_coe
#check Finset.card_powersetCard
#check Finset.card_bij
#check Finset.sum_le_sum
#check Finset.single_le_sum
#check Finset.sum_range_succ



end Problem
