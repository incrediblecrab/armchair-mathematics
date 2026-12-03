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


noncomputable def edgeSlope {n : ℕ} (h : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  cubeCoord x i * (h x - h (flipAt i x)) / 2

noncomputable def orientationSum {n : ℕ} (h : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, cubeCoord x i * thresholdSign (edgeSlope h i x)

theorem orientation_flip_twice {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases e : j = i
  · subst j
    simp [flipAt, Function.update]
  · simp [flipAt, Function.update, e]

theorem orientation_sum_flip {n : ℕ} (i : Fin n) (k : Cube n → ℝ) :
    (∑ x : Cube n, k (flipAt i x)) = ∑ x : Cube n, k x := by
  let e : Cube n ≃ Cube n :=
    ⟨flipAt i, flipAt i, orientation_flip_twice i, orientation_flip_twice i⟩
  exact e.sum_comp k

theorem orientation_coord_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases e : x i <;> simp [cubeCoord, flipAt, Function.update, e]

theorem orientation_slope_flip {n : ℕ} (h : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    edgeSlope h i (flipAt i x) = edgeSlope h i x := by
  unfold edgeSlope
  rw [orientation_coord_flip, orientation_flip_twice]
  ring

theorem orientation_pair_scalar (u v t z : ℝ) (hz : z = 1 ∨ z = -1) :
    (thresholdSign (u-t) - thresholdSign (v-t)) * (z * thresholdSign (z*(u-v)/2)) =
      2 * (if thresholdSign (u-t) ≠ thresholdSign (v-t) then (1 : ℝ) else 0) := by
  rcases hz with rfl | rfl <;> unfold thresholdSign <;> split_ifs <;>
    norm_num at * <;> linarith

theorem orientation_pair_count {n : ℕ} (h : Cube n → ℝ) (t : ℝ) (i : Fin n) :
    ((sensitiveVertices (fun x => thresholdSign (h x - t)) i).card : ℝ) =
      ∑ x : Cube n, thresholdSign (h x - t) *
        (cubeCoord x i * thresholdSign (edgeSlope h i x)) := by
  classical
  let f := fun x => thresholdSign (h x - t)
  let a := fun x => f x * (cubeCoord x i * thresholdSign (edgeSlope h i x))
  have pair (x : Cube n) : a x + a (flipAt i x) =
      2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) := by
    calc
      _ = (f x - f (flipAt i x)) * (cubeCoord x i * thresholdSign (edgeSlope h i x)) := by
        dsimp only [a]
        rw [orientation_coord_flip, orientation_slope_flip]
        ring
      _ = _ := orientation_pair_scalar _ _ _ _ (by cases e : x i <;> simp [cubeCoord, e])
  have s := Finset.sum_congr (s := Finset.univ) rfl (fun x _ => pair x)
  rw [Finset.sum_add_distrib, orientation_sum_flip, ← Finset.mul_sum] at s
  have count : (∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
      (sensitiveVertices f i).card := by
    simp [sensitiveVertices, ← Finset.sum_filter]
  rw [count] at s
  change ((sensitiveVertices f i).card : ℝ) = ∑ x : Cube n, a x
  linarith



end Problem
