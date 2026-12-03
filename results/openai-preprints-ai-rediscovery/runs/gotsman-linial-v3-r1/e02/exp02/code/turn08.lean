import Mathlib

namespace Problem

abbrev Cube (n : ℕ) := Fin n → Bool

def cubeCoord {n : ℕ} (x : Cube n) (i : Fin n) : ℝ :=
  if x i then 1 else -1

def flipAt {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!(x i))

noncomputable def thresholdSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

noncomputable def sensitiveVertices {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ f (flipAt i x)

noncomputable def averageSensitivity {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

def IsMultilinear {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1

noncomputable def polynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Cube n) : ℝ :=
  MvPolynomial.eval (cubeCoord x) p

noncomputable def polynomialThreshold {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Cube n → ℝ :=
  fun x => thresholdSign (polynomialValue p x)

def P : Prop :=
  ∃ C : ℝ, ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n →
    ∀ p : MvPolynomial (Fin n) ℝ,
      IsMultilinear p → p.totalDegree ≤ d →
        averageSensitivity (polynomialThreshold p) ≤ C * (d : ℝ) * Real.sqrt (n : ℝ)


-- F(s) is the probability that the other blocks have energy at least t-s.
-- This converts concentration at one coarse scale w into the weighted edge
-- crossing bound, with no pointwise estimate for a thin annulus.
theorem block_threshold_flux_of_coarse
    (F : ℝ → ℝ) (p : ℕ → ℝ) (w Q : ℝ) (hw : 0 < w) (hQ : 0 ≤ Q)
    (hmono : Monotone F) (hwin : ∀ s, F (s+w) - F s ≤ Q)
    (hp : Antitone p) (hp0 : ∀ i, 0 ≤ p i) (m : ℕ) :
    (∑ i ∈ Finset.range m, p i *
      (F (4 * ((i+1 : ℕ) : ℝ)^2) - F (4 * (i : ℝ)^2))) ≤
      p 0 * Q + 4 * (Q/w) *
        ∑ i ∈ Finset.range m, p i * (2*(i : ℝ)+1) := by
  have iter (j : ℕ) : F ((j : ℝ)*w) - F 0 ≤ (j : ℝ)*Q := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := hwin ((j : ℝ)*w)
      simp only [Nat.cast_succ, add_mul, one_mul]
      linarith only [step, ih]
  have coarse (x : ℝ) (hx : 0 ≤ x) : F x - F 0 ≤ Q + (Q/w)*x := by
    let j := ⌊x/w⌋₊
    have hj : (j : ℝ) ≤ x/w := Nat.floor_le (div_nonneg hx hw.le)
    have hxj : x/w < (j : ℝ)+1 := Nat.lt_floor_add_one _
    have hf := hmono ((div_lt_iff₀ hw).mp hxj).le
    have hi := iter (j+1)
    rw [Nat.cast_succ] at hi
    have hm := mul_le_mul_of_nonneg_right hj hQ
    rw [show x/w*Q = Q/w*x by ring] at hm
    linarith only [hf, hi, hm]
  let s (i : ℕ) := F (4*(i : ℝ)^2)
  let A := 4*(Q/w)
  have prefix (i : ℕ) : s i - s 0 ≤ Q + A*(i : ℝ)^2 := by
    simpa [s, A, mul_assoc, mul_comm, mul_left_comm] using
      coarse (4*(i : ℝ)^2) (by positivity)
  have aux (n : ℕ) :
      (∑ i ∈ Finset.range n, p i * (s (i+1) - s i)) +
        p n * (Q + A*(n : ℝ)^2 - (s n - s 0)) ≤
      p 0 * Q + A * ∑ i ∈ Finset.range n, p i * (2*(i : ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := mul_le_mul_of_nonneg_right (hp (Nat.le_succ n))
        (sub_nonneg.mpr (prefix (n+1)))
      simp only [Finset.sum_range_succ, Nat.cast_succ] at step ⊢
      linarith only [ih, step]
  have rem := mul_nonneg (hp0 m) (sub_nonneg.mpr (prefix m))
  change (∑ i ∈ Finset.range m, p i * (s (i+1) - s i)) ≤
    p 0 * Q + A * ∑ i ∈ Finset.range m, p i * (2*(i : ℝ)+1)
  linarith only [aux m, rem]



end Problem
