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

set_option maxHeartbeats 3000000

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
  have two : C (2 : ℝ) = (1 + 1 : ℝ[X]) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
  have he (i : Fin n) :
      (1 - X) * C (sign (x i)) + (1 + X) =
        C (2 : ℝ) * (if x i = true then X else 1) := by
    cases h : x i <;> simp [sign, two] <;> ring
  calc
    _ = ∏ i, ((1 - X) * C (sign (x i)) + (1 + X)) := by
      simp_rw [he]
      rw [Finset.prod_mul_distrib]
      simp [Finset.prod_ite, layerWeight]
    _ = _ := by
      rw [Finset.prod_add]
      simp [Finset.prod_mul_distrib, layerKernel, character,
        Finset.card_sdiff_of_subset, mul_right_comm]

private theorem layer_fourier {n : ℕ} (f : Cube (Fin n) → ℝ) :
    layerPoly f = ∑ s : Finset (Fin n), C (fourierCoeff f s) * layerKernel n s.card := by
  classical
  let J : Fintype (Cube (Fin n)) := inferInstance
  have hJ : (@Fintype.card _ J : ℝ) = 2 ^ n := by simp [J, Cube]
  have hcard (I : Fintype (Cube (Fin n))) : (@Fintype.card _ I : ℝ) = 2 ^ n :=
    (congrArg (fun Q : Fintype (Cube (Fin n)) => (@Fintype.card _ Q : ℝ))
      (Subsingleton.elim I J)).trans hJ
  have huniv (I K : Fintype (Cube (Fin n))) : @Finset.univ _ I = @Finset.univ _ K :=
    congrArg (fun Q : Fintype (Cube (Fin n)) => @Finset.univ _ Q) (Subsingleton.elim I K)
  have hc (s : Finset (Fin n)) :
      (C (2 : ℝ)) ^ n * C (fourierCoeff f s) =
        ∑ x, C (f x) * C (character s x) := by
    have h : (2 : ℝ)^n * fourierCoeff f s = ∑ x, f x * character s x := by
      unfold fourierCoeff average
      rw [hcard, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ)^n ≠ 0), one_mul] <;>
        exact congrArg (fun u : Finset (Cube (Fin n)) => ∑ x ∈ u, f x * character s x)
          (huniv _ _)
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

private theorem layer_certificate {n d : ℕ} (f : Cube (Fin n) → ℝ)
    (hd : fourierDegree f ≤ d) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ j ≤ d, L (layerKernel n j) = if j = 1 then 1 else 0) :
    L (layerPoly f) = singletonSum f := by
  classical
  rw [layer_fourier, ← layer_singletons]
  simp only [← Polynomial.smul_eq_C_mul, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hz : fourierCoeff f s = 0
  · simp [hz]
  · have hs : s.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    rw [hL s.card (hs.trans hd)]
    split <;> simp

private theorem layer_vanish {n d : ℕ} (f : Cube (Fin n) → ℝ)
    (hd : fourierDegree f ≤ d) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ j ≤ d, L (layerKernel n j) = 0) :
    L (layerPoly f) = 0 := by
  classical
  rw [layer_fourier]
  simp only [← Polynomial.smul_eq_C_mul, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hz : fourierCoeff f s = 0
  · simp [hz]
  · have hs : s.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    rw [hL s.card (hs.trans hd), mul_zero]

private theorem unweighted_layers (n : ℕ) :
    (∑ x : Cube (Fin n), (X : ℝ[X]) ^ layerWeight x) = (X+1)^n := by
  classical
  calc
    _ = ∑ x : Cube (Fin n), ∏ i : Fin n, (if x i = true then (X : ℝ[X]) else 1) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Finset.prod_ite, layerWeight]
    _ = ∏ _i : Fin n, ∑ b : Bool, (if b = true then (X : ℝ[X]) else 1) :=
      (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b = true then (X : ℝ[X]) else 1)).symm
    _ = _ := by simp

private theorem layerSumCoeff {α : Type*} (s : Finset α) (g : α → ℝ[X]) (k : ℕ) :
    (∑ x ∈ s, g x).coeff k = ∑ x ∈ s, (g x).coeff k := by
  change lcoeff ℝ k (∑ x ∈ s, g x) = ∑ x ∈ s, lcoeff ℝ k (g x)
  rw [map_sum]

private theorem layer_coeff_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) (k : ℕ) :
    |(layerPoly f).coeff k| ≤ (n.choose k : ℝ) := by
  classical
  have hc := congrArg (fun p : ℝ[X] => p.coeff k) (unweighted_layers n)
  simp only [layerSumCoeff, coeff_X_pow, coeff_X_add_one_pow] at hc
  rw [← hc]
  simp only [layerPoly, layerSumCoeff, coeff_C_mul, coeff_X_pow]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro x _
  rcases hf x with h|h <;> by_cases he : k = layerWeight x <;> simp [h, he]

private theorem layer_endpoint {n : ℕ} (f : Cube (Fin n) → ℝ) :
    (layerPoly f).coeff 0 = f (fun _ => false) := by
  classical
  let z : Cube (Fin n) := fun _ => false
  have hz (x : Cube (Fin n)) : 0 = layerWeight x ↔ x = z := by
    constructor
    · intro h
      have hempty : (Finset.univ.filter (fun i => x i = true)) = ∅ :=
        Finset.card_eq_zero.mp h.symm
      funext i
      cases hi : x i with
      | false => rfl
      | true =>
        have hm : i ∈ Finset.univ.filter (fun i => x i = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        simp [hempty] at hm
    · rintro rfl
      simp [z, layerWeight]
  simp only [layerPoly, layerSumCoeff, coeff_C_mul, coeff_X_pow, hz, mul_ite, mul_one, mul_zero]
  simp [z]

private def kVal : ℕ → ℕ → ℕ → ℤ
  | 0, b, k => b.choose k
  | a+1, b, 0 => kVal a b 0
  | a+1, b, k+1 => kVal a b (k+1) - kVal a b k

private theorem kernelCoeff (a b k : ℕ) :
    (((1 - X)^a * (1 + X)^b : ℝ[X]).coeff k) = (kVal a b k : ℝ) := by
  induction a generalizing k with
  | zero => simp [kVal, add_comm (1 : ℝ[X]) X, coeff_X_add_one_pow]
  | succ a ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul]
    cases k <;> simp [kVal, ih]

private noncomputable def layerGap (n k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  lcoeff ℝ k - lcoeff ℝ (n-k)

private theorem gap_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) (k : ℕ) :
    layerGap n k (layerPoly f) ≤ (n.choose k : ℝ) + (n.choose (n-k) : ℝ) := by
  simp only [layerGap, LinearMap.sub_apply, lcoeff_apply]
  linarith [(abs_le.mp (layer_coeff_bound f hf k)).2,
    (abs_le.mp (layer_coeff_bound f hf (n-k))).1]

theorem quintic_eleven_bound (f : Cube (Fin 11) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 5) : singletonSum f ≤ 17/8 := by
  let L := (1/160 : ℝ) • layerGap 11 3 + (1/32 : ℝ) • layerGap 11 0
  have hL (j : ℕ) (hj : j ≤ 5) : L (layerKernel 11 j) = if j = 1 then 1 else 0 := by
    simp only [L, layerGap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      lcoeff_apply, smul_eq_mul, layerKernel, kernelCoeff]
    interval_cases j <;> norm_num [kVal, Nat.choose]
  rw [← layer_certificate f hd L hL]
  simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have h3 := gap_bound f hf 3
  have h0 := gap_bound f hf 0
  norm_num [Nat.choose] at h3 h0
  linarith

theorem septic_thirteen_bound (f : Cube (Fin 13) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 7) : singletonSum f ≤ 247/96 := by
  let L := (1/4032 : ℝ) • layerGap 13 5 + (1/896 : ℝ) • layerGap 13 4 +
    (1/504 : ℝ) • layerGap 13 2 + (1/896 : ℝ) • layerGap 13 1
  have hL (j : ℕ) (hj : j ≤ 7) : L (layerKernel 13 j) = if j = 1 then 1 else 0 := by
    simp only [L, layerGap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      lcoeff_apply, smul_eq_mul, layerKernel, kernelCoeff]
    interval_cases j <;> norm_num [kVal, Nat.choose]
  rw [← layer_certificate f hd L hL]
  simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have h5 := gap_bound f hf 5
  have h4 := gap_bound f hf 4
  have h2 := gap_bound f hf 2
  have h1 := gap_bound f hf 1
  norm_num [Nat.choose] at h5 h4 h2 h1
  linarith

theorem cubic_nine_bound (f : Cube (Fin 9) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 3) : singletonSum f ≤ 9/5 := by
  let L := (1/40 : ℝ) • layerGap 9 2
  have hL (j : ℕ) (hj : j ≤ 3) : L (layerKernel 9 j) = if j = 1 then 1 else 0 := by
    simp only [L, layerGap, LinearMap.smul_apply, LinearMap.sub_apply,
      lcoeff_apply, smul_eq_mul, layerKernel, kernelCoeff]
    interval_cases j <;> norm_num [kVal, Nat.choose]
  rw [← layer_certificate f hd L hL]
  simp only [L, LinearMap.smul_apply, smul_eq_mul]
  have h2 := gap_bound f hf 2
  norm_num [Nat.choose] at h2
  linarith

theorem cubic_eight_bound (f : Cube (Fin 8) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 3) : singletonSum f ≤ 9/5 := by
  let L := (1/40 : ℝ) • layerGap 8 2 + (1/40 : ℝ) • layerGap 8 1
  have hL (j : ℕ) (hj : j ≤ 3) : L (layerKernel 8 j) = if j = 1 then 1 else 0 := by
    simp only [L, layerGap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      lcoeff_apply, smul_eq_mul, layerKernel, kernelCoeff]
    interval_cases j <;> norm_num [kVal, Nat.choose]
  rw [← layer_certificate f hd L hL]
  simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have h2 := gap_bound f hf 2
  have h1 := gap_bound f hf 1
  norm_num [Nat.choose] at h2 h1
  linarith

theorem cubic_seven_strict (f : Cube (Fin 7) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 3) : singletonSum f < 7/4 := by
  let L := (1/48 : ℝ) • layerGap 7 2 + (1/16 : ℝ) • layerGap 7 1
  have hL (j : ℕ) (hj : j ≤ 3) : L (layerKernel 7 j) = if j = 1 then 1 else 0 := by
    simp only [L, layerGap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      lcoeff_apply, smul_eq_mul, layerKernel, kernelCoeff]
    interval_cases j <;> norm_num [kVal, Nat.choose]
  let K := (42 : ℝ) • lcoeff ℝ 0 - (18 : ℝ) • lcoeff ℝ 1 +
    (5 : ℝ) • lcoeff ℝ 2 - (2 : ℝ) • lcoeff ℝ 5 + (3 : ℝ) • lcoeff ℝ 6
  have hK (j : ℕ) (hj : j ≤ 3) : K (layerKernel 7 j) = 0 := by
    simp only [K, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      lcoeff_apply, smul_eq_mul, layerKernel, kernelCoeff]
    interval_cases j <;> norm_num [kVal, Nat.choose]
  have hk := layer_vanish f hd K hK
  simp only [K, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    lcoeff_apply, smul_eq_mul, layer_endpoint] at hk
  rw [← layer_certificate f hd L hL]
  simp only [L, layerGap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    lcoeff_apply, smul_eq_mul]
  have h1 := (abs_le.mp (layer_coeff_bound f hf 1)).2
  have h2 := (abs_le.mp (layer_coeff_bound f hf 2)).2
  have h5 := (abs_le.mp (layer_coeff_bound f hf 5)).1
  have h6 := (abs_le.mp (layer_coeff_bound f hf 6)).1
  norm_num [Nat.choose] at h1 h2 h5 h6
  rcases hf (fun _ => false) with he|he <;> linarith



end Problem
