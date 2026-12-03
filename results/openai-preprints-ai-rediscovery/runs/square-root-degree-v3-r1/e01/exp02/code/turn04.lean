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
    cases h : x i <;> simp [sign] <;> ring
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
  rw [layer_regroup, level_regroup f (fun k => (1-t)^k * (1+t)^(n-k))]
  symm
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) = 2^n := by simp [Cube, Fintype.card_pi]
  have hcf (s : Finset (Fin n)) :
      fourierCoeff f s = average (fun x : Cube (Fin n) => f x * character s x) := by
    unfold fourierCoeff
    first | rfl | congr 1 <;> exact Subsingleton.elim _ _
  calc
    _ = ∑ s : Finset (Fin n), ∑ x : Cube (Fin n),
        ((2:ℝ)^n)⁻¹ * f x * (character s x * ((1-t)^s.card * (1+t)^(n-s.card))) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hcf, average, hc, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.mul_sum, layer_kernel]
      field_simp

set_option maxHeartbeats 0 in
theorem seven_cubic_identities (f : Cube (Fin 7) → ℝ) (hd : fourierDegree f ≤ 3) :
    (48 * singletonSum f =
      3 * (layerTotal f 1 - layerTotal f 6) + layerTotal f 2 - layerTotal f 5) ∧
    (layerTotal f 5 =
      -84 * layerTotal f 0 + 45 * layerTotal f 1 - 20 * layerTotal f 2 + 6 * layerTotal f 3) ∧
    (8 * singletonSum f =
      49 * layerTotal f 0 - 25 * layerTotal f 1 + 11 * layerTotal f 2 - 3 * layerTotal f 3) := by
  have h := layer_transform f
  have hz (k : ℕ) (hk : 3 < k) := levelTotal_zero_of_lt f (lt_of_le_of_lt hd hk)
  simp (disch := decide) only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hz, zero_mul, add_zero, levelTotal_one] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  have h5 := h 3
  have h6 := h (-3)
  have h7 := h 4
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7]

set_option maxHeartbeats 0 in
theorem eleven_quintic_identity (f : Cube (Fin 11) → ℝ) (hd : fourierDegree f ≤ 5) :
    160 * singletonSum f =
      5 * (layerTotal f 0 - layerTotal f 11) + layerTotal f 3 - layerTotal f 8 := by
  have h := layer_transform f
  have hz (k : ℕ) (hk : 5 < k) := levelTotal_zero_of_lt f (lt_of_le_of_lt hd hk)
  simp (disch := decide) only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hz, zero_mul, add_zero, levelTotal_one] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  have h5 := h 3
  have h6 := h (-3)
  have h7 := h 4
  have h8 := h (-4)
  have h9 := h 5
  have h10 := h (-5)
  have h11 := h 6
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem layer_card (n j : ℕ) :
    (Finset.univ.filter (fun x : Cube (Fin n) => layerWeight x = j)).card = n.choose j := by
  classical
  let bits (x : Cube (Fin n)) := Finset.univ.filter (fun i => x i = true)
  calc
    _ = (Finset.univ.powersetCard j : Finset (Finset (Fin n))).card := by
      apply Finset.card_bij (fun x _ => bits x)
      · intro x hx
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x hx y hy e
        funext i
        have hm : i ∈ bits x ↔ i ∈ bits y := by rw [e]
        have he : x i = true ↔ y i = true := by simpa [bits] using hm
        cases ex : x i <;> cases ey : y i <;> simp_all
      · intro s hs
        let x : Cube (Fin n) := fun i => decide (i ∈ s)
        have he : bits x = s := by ext i; simp [bits, x]
        have hw : layerWeight x = j := by
          change (bits x).card = j
          rw [he]
          exact (Finset.mem_powersetCard.mp hs).2
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, he⟩
    _ = _ := by simp

noncomputable def negCount {n : ℕ} (f : Cube (Fin n) → ℝ) (j : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun x => layerWeight x = j)).filter (fun x => f x = -1)).card

theorem negCount_le {n : ℕ} (f : Cube (Fin n) → ℝ) (j : ℕ) :
    negCount f j ≤ n.choose j := by
  classical
  unfold negCount
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (layer_card n j)

theorem layerTotal_eq_counts {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) (j : ℕ) :
    layerTotal f j = (n.choose j : ℝ) - 2 * negCount f j := by
  classical
  let S := Finset.univ.filter (fun x : Cube (Fin n) => layerWeight x = j)
  calc
    layerTotal f j = ∑ x ∈ S, (1 - 2 * (if f x = -1 then (1:ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rcases hf x with h | h <;> norm_num [h]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [← Finset.sum_filter, S, negCount, layer_card]

theorem abs_layerTotal_le {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) (j : ℕ) :
    |layerTotal f j| ≤ (n.choose j : ℝ) := by
  rw [layerTotal_eq_counts f hf, abs_le]
  have hu : (negCount f j : ℝ) ≤ (n.choose j : ℝ) := by exact_mod_cast negCount_le f j
  have hl : (0 : ℝ) ≤ negCount f j := by positivity
  constructor <;> linarith

theorem eleven_quintic_bound (f : Cube (Fin 11) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 5) : |singletonSum f| ≤ 17 / 8 := by
  have hb (j : ℕ) := abs_le.mp (abs_layerTotal_le f hf j)
  have h0 := hb 0
  have h3 := hb 3
  have h8 := hb 8
  have h11 := hb 11
  norm_num [Nat.choose] at h0 h3 h8 h11
  have h := eleven_quintic_identity f hd
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h3.1, h3.2, h8.1, h8.2, h11.1, h11.2]

theorem seven_cubic_bound (f : Cube (Fin 7) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 3) : singletonSum f ≤ 3 / 2 := by
  obtain ⟨h, hp, hg⟩ := seven_cubic_identities f hd
  simp only [layerTotal_eq_counts f hf] at h hp hg
  norm_num [Nat.choose] at h hp hg
  let m : ℤ := 25 * (negCount f 1 : ℤ) - 11 * (negCount f 2 : ℤ) +
    3 * (negCount f 3 : ℤ) - 49 * (negCount f 0 : ℤ)
  have hm : (m : ℝ) = 4 * singletonSum f := by
    dsimp [m]
    push_cast
    linarith only [hg]
  by_contra! hbad
  have h6m : (6:ℤ) < m := by
    exact_mod_cast (show (6:ℝ) < (m:ℝ) by linarith only [hm, hbad])
  have h7m : (7:ℤ) ≤ m := by omega
  have h7 : (7:ℝ) ≤ 4 * singletonSum f := by rw [← hm]; exact_mod_cast h7m
  have hlo (j : ℕ) : (0:ℝ) ≤ negCount f j := by positivity
  have hhi (j : ℕ) : (negCount f j : ℝ) ≤ ((7 : ℕ).choose j : ℝ) := by
    exact_mod_cast negCount_le f j
  have hu5 := hhi 5
  have hu6 := hhi 6
  norm_num [Nat.choose] at hu5 hu6
  have h1 : (negCount f 1 : ℝ) = 0 := by
    linarith only [h, h7, hlo 1, hlo 2, hu5, hu6]
  have h5 : (negCount f 5 : ℝ) = 21 := by
    linarith only [h, h7, hlo 1, hlo 2, hu5, hu6]
  have he : 21 + 84 * negCount f 0 + 20 * negCount f 2 = 6 * negCount f 3 := by
    exact_mod_cast (show (21:ℝ) + 84 * (negCount f 0 : ℝ) + 20 * (negCount f 2 : ℝ) =
      6 * (negCount f 3 : ℝ) by linarith only [hp, h1, h5])
  omega



end Problem
