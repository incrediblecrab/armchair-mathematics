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


-- Bernoulli-p response of a bit gate, conditioning on its first input.
noncomputable def blockResponse : (n : ℕ) → (Cube (Fin n) → Bool) → ℝ → ℝ
  | 0, g, _ => if g (fun i => Fin.elim0 i) then 1 else 0
  | n + 1, g, p =>
    (1 - p) * blockResponse n (fun x => g (Fin.cons false x)) p +
    p * blockResponse n (fun x => g (Fin.cons true x)) p

private theorem block_sq_step {w m z t b : ℝ} (hw : 0 < w) (hm : 0 ≤ m)
    (hz : 0 ≤ z) (ht : w * t^2 ≤ m * z) :
    w * (t + b)^2 ≤ (m + 1) * (z + w * b^2) := by
  rcases eq_or_lt_of_le hm with he | hp
  · have hm0 : m = 0 := he.symm
    subst m
    have ht0 : t = 0 := by
      by_contra hn
      have hh := mul_pos hw (sq_pos_of_ne_zero hn)
      nlinarith only [hh, ht]
    subst t
    nlinarith only [hz]
  · by_contra! bad
    have hbad := mul_lt_mul_of_pos_left bad hp
    have hgood := mul_le_mul_of_nonneg_left ht (show 0 ≤ m + 1 by linarith)
    have hrem := mul_nonneg hw.le (sq_nonneg (t - m * b))
    nlinarith only [hbad, hgood, hrem]

theorem blockResponse_information (n : ℕ) (g : Cube (Fin n) → Bool)
    (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    ∃ v : ℝ, HasDerivAt (blockResponse n g) v p ∧
      0 ≤ blockResponse n g p * (1 - blockResponse n g p) ∧
      p * (1-p) * v^2 ≤ (n : ℝ) * (blockResponse n g p * (1 - blockResponse n g p)) := by
  induction n generalizing g with
  | zero =>
    refine ⟨0, ?_, ?_, ?_⟩
    · exact hasDerivAt_const _ _
    · cases h : g (fun i : Fin 0 => Fin.elim0 i) <;> simp [blockResponse, h]
    · simp
  | succ n ih =>
    let g0 : Cube (Fin n) → Bool := fun x => g (Fin.cons false x)
    let g1 : Cube (Fin n) → Bool := fun x => g (Fin.cons true x)
    obtain ⟨s, hs, ha, h0⟩ := ih g0
    obtain ⟨r, hr, hb, h1⟩ := ih g1
    let a := blockResponse n g0 p
    let b := blockResponse n g1 p
    let t := (1-p)*s + p*r
    let y := (1-p)*a + p*b
    let z := (1-p)*(a*(1-a)) + p*(b*(1-b))
    change 0 ≤ a*(1-a) at ha
    change 0 ≤ b*(1-b) at hb
    change p*(1-p)*s^2 ≤ (n : ℝ)*(a*(1-a)) at h0
    change p*(1-p)*r^2 ≤ (n : ℝ)*(b*(1-b)) at h1
    have hq0 : 0 ≤ 1-p := sub_nonneg.mpr hq.le
    have hw := mul_pos hp (sub_pos.mpr hq)
    have hz : 0 ≤ z := add_nonneg (mul_nonneg hq0 ha) (mul_nonneg hp.le hb)
    have hy : y*(1-y) = z + p*(1-p)*(b-a)^2 := by
      dsimp only [y, z]
      ring
    have ht : p*(1-p)*t^2 ≤ (n : ℝ)*z := by
      have hA := mul_le_mul_of_nonneg_left h0 hq0
      have hB := mul_le_mul_of_nonneg_left h1 hp.le
      have hC := mul_nonneg (mul_nonneg hw.le hw.le) (sq_nonneg (s-r))
      dsimp only [t, z]
      nlinarith only [hA, hB, hC]
    refine ⟨t + (b-a), ?_, ?_, ?_⟩
    · change HasDerivAt
        (fun q : ℝ => (1-q)*blockResponse n g0 q + q*blockResponse n g1 q) _ p
      have hl : HasDerivAt (fun q : ℝ => 1-q) (-1) p := by
        simpa using ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))
      convert (hl.mul hs).add ((hasDerivAt_id p).mul hr) using 1 <;>
        simp [t, a, b] <;> ring
    · change 0 ≤ y*(1-y)
      rw [hy]
      exact add_nonneg hz (mul_nonneg hw.le (sq_nonneg _))
    · change p*(1-p)*(t+(b-a))^2 ≤ ((n+1 : ℕ) : ℝ)*(y*(1-y))
      rw [Nat.cast_succ, hy]
      exact block_sq_step hw (Nat.cast_nonneg n) hz ht

-- This excludes full-degree gates in both branches of the crossing search.
theorem block_crossing_slope_sq_le (n : ℕ) (g : Cube (Fin n) → Bool)
    (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (cross : blockResponse n g p = p ∨ blockResponse n g p = 1-p) :
    (deriv (blockResponse n g) p)^2 ≤ (n : ℝ) := by
  obtain ⟨v, hv, _, H⟩ := blockResponse_information n g p hp hq
  have hvar : blockResponse n g p * (1 - blockResponse n g p) = p*(1-p) := by
    rcases cross with h | h <;> rw [h] <;> ring
  rw [hvar] at H
  rw [hv.deriv]
  by_contra! bad
  have hh := mul_lt_mul_of_pos_left bad (mul_pos hp (sub_pos.mpr hq))
  nlinarith only [hh, H]



end Problem
