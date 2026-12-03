```lean
namespace SignedMask.Six

def sg (b : Bool) : ℤ := if b then -1 else 1

@[simp] theorem cast_sg (b : Bool) : (sg b : ℝ) = sign b := by
  cases b <;> norm_num [sg, sign]

def idx (x : Cube (Fin 6)) : ℕ := ∑ i : Fin 6, if x i then 2^i.val else 0

def truth (x : Cube (Fin 6)) : ℤ :=
  sg ((0xe0ecea7f01a8c8f8 : ℕ).testBit (idx x))

noncomputable def gate (x : Cube (Fin 6)) : ℝ := truth x

def num (s : Finset (Fin 6)) : ℤ :=
  ∑ x : Cube (Fin 6), truth x * ∏ i ∈ s, sg (x i)

theorem coeff_num (s : Finset (Fin 6)) :
    fourierCoeff gate s = (64 : ℝ)⁻¹ * (num s : ℝ) := by
  classical
  have hc : Fintype.card (Cube (Fin 6)) = 64 := by norm_num [Cube, Fintype.card_pi]
  have hcard (F : Fintype (Cube (Fin 6))) : @Fintype.card _ F = 64 :=
    (congrArg (fun G : Fintype (Cube (Fin 6)) => @Fintype.card _ G)
      (Subsingleton.elim _ _)).trans hc
  simp only [fourierCoeff, average, hcard, Nat.cast_ofNat, num, gate, character,
    Int.cast_sum, Int.cast_mul, Int.cast_prod, cast_sg]
  <;> congr 1
  <;> exact Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)

def code (j : Fin 4) : ℕ := ![7, 25, 44, 50] j

def mask (j : Fin 4) : Finset (Fin 6) :=
  Finset.univ.filter (fun i : Fin 6 => (code j).testBit i.val)

def align (i : Fin 6) : ℤ := if i = 3 ∨ i = 4 then -1 else 1

def inc (i : Fin 6) (j : Fin 4) : ℤ := if i ∈ mask j then 1 else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sharp_data :
    (∀ j : Fin 4, num (mask j) ≠ 0) ∧
    (∀ i : Fin 6, num {i} = 16 * align i) ∧
    (∀ i : Fin 6, (∑ j : Fin 4, inc i j) = 2) ∧
    (∀ s : Finset (Fin 6), num s ≠ 0 → s.card ≤ 3) := by decide +kernel

theorem single_coeff (i : Fin 6) : fourierCoeff gate {i} = (align i : ℝ) / 4 := by
  rw [coeff_num, sharp_data.2.1]
  push_cast
  ring

theorem align_sq (i : Fin 6) : (align i : ℝ)^2 = 1 := by
  unfold align
  split_ifs <;> norm_num

theorem sharp_weighted (r : Fin 6 → ℝ) (D : ℝ)
    (h : ∀ s, fourierCoeff gate s ≠ 0 → (∑ i ∈ s, r i^2) ≤ D) :
    (∑ i, fourierCoeff gate {i} * r i)^2 ≤ (3/4 : ℝ) * D := by
  classical
  have hi (i : Fin 6) : (∑ j : Fin 4, (inc i j : ℝ)) = 2 := by
    exact_mod_cast sharp_data.2.2.1 i
  have cost (j : Fin 4) : (∑ i ∈ mask j, r i^2) ≤ D := by
    apply h
    rw [coeff_num]
    apply mul_ne_zero (by norm_num)
    exact_mod_cast sharp_data.1 j
  have restrictCost (j : Fin 4) :
      (∑ i, (inc i j : ℝ) * r i^2) = ∑ i ∈ mask j, r i^2 := by
    calc
      _ = ∑ i ∈ mask j, (inc i j : ℝ) * r i^2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hn
        simp [inc, hn]
      _ = _ := Finset.sum_congr rfl fun i hm => by simp [inc, hm]
  have budget : 2 * (∑ i, r i^2) ≤ 4 * D := calc
    _ = ∑ i, (∑ j : Fin 4, (inc i j : ℝ)) * r i^2 := by
      simp only [hi, Finset.mul_sum]
    _ = ∑ j, ∑ i, (inc i j : ℝ) * r i^2 := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ ∑ _j : Fin 4, D := Finset.sum_le_sum fun j _ => (restrictCost j).trans_le (cost j)
    _ = _ := by simp
  let c (i : Fin 6) := (align i : ℝ) * r i
  let m := ∑ i, fourierCoeff gate {i} * r i
  have hc : ∑ i, c i = 4*m := by
    dsimp only [m, c]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [single_coeff]
    ring
  have csq (i : Fin 6) : c i ^ 2 = r i ^ 2 := by simp [c, mul_pow, align_sq]
  have hv : 0 ≤ ∑ i, (3 * c i - 2 * m)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have expand (i : Fin 6) :
      (3*c i - 2*m)^2 = (9*r i^2 - (12*m)*c i) + 4*m^2 := by
    rw [← csq i]
    ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hv
  change m^2 ≤ _
  nlinarith only [budget, hv]

theorem sharp_attained :
    (∑ i, fourierCoeff gate {i} * (align i : ℝ))^2 = (9/4 : ℝ) ∧
    ∀ s, fourierCoeff gate s ≠ 0 → ∑ i ∈ s, (align i : ℝ)^2 ≤ 3 := by
  constructor
  · have one (i : Fin 6) : fourierCoeff gate {i} * (align i : ℝ) = 1/4 := by
      rw [single_coeff]
      nlinarith only [align_sq i]
    norm_num [one]
  · intro s hs
    have hn : num s ≠ 0 := by
      intro hz
      exact hs (by simp [coeff_num, hz])
    have hc : (s.card : ℝ) ≤ 3 := by exact_mod_cast sharp_data.2.2.2 s hn
    simpa [align_sq] using hc

end SignedMask.Six
```
