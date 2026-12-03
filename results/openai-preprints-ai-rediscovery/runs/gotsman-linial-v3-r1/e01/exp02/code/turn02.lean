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


set_option maxHeartbeats 800000 in
theorem signed_orientation_square_bound {n : ℕ} (g : Fin n → Cube n → ℝ)
    (hinv : ∀ i x, g i (flipAt i x) = g i x)
    (hsgn : ∀ i x, g i x = 1 ∨ g i x = -1) :
    (∑ x : Cube n, (∑ i : Fin n, cubeCoord x i * g i x)^2) ≤
      (2 : ℝ)^n * ((n : ℝ) + ∑ i : Fin n, averageSensitivity (g i)) := by
  classical
  have perm (j : Fin n) (k : Cube n → ℝ) :
      (∑ x : Cube n, k (flipAt j x)) = ∑ x : Cube n, k x := by
    have inv (x : Cube n) : flipAt j (flipAt j x) = x := by
      funext i
      by_cases e : i = j
      · subst i
        simp [flipAt, Function.update]
      · simp [flipAt, Function.update, e]
    exact (Equiv.mk (flipAt j) (flipAt j) inv inv).sum_comp k
  have pm (x : Cube n) (i : Fin n) : cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
    cases e : x i <;> simp [cubeCoord, e]
  have onFlip (x : Cube n) (j : Fin n) : cubeCoord (flipAt j x) j = -cubeCoord x j := by
    cases e : x j <;> simp [cubeCoord, flipAt, Function.update, e]
  have offFlip (x : Cube n) (i j : Fin n) (h : i ≠ j) :
      cubeCoord (flipAt j x) i = cubeCoord x i := by
    simp [cubeCoord, flipAt, Function.update, h]
  let b := fun (i : Fin n) (x : Cube n) => cubeCoord x i * g i x
  have crossBound (i j : Fin n) (h : i ≠ j) :
      (∑ x : Cube n, b i x * b j x) ≤ ((sensitiveVertices (g i) j).card : ℝ) := by
    let k := fun x : Cube n => b i x * b j x
    have pair (x : Cube n) : k x + k (flipAt j x) ≤
        2 * (if g i x ≠ g i (flipAt j x) then (1 : ℝ) else 0) := by
      dsimp only [k, b]
      rw [offFlip x i j h, onFlip x j, hinv j x]
      rcases pm x i with hi | hi <;> rcases pm x j with hj | hj <;>
        rcases hsgn i x with hu | hu <;> rcases hsgn i (flipAt j x) with hv | hv <;>
        rcases hsgn j x with hw | hw <;> norm_num [hi, hj, hu, hv, hw]
    have s := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pair x)
    rw [Finset.sum_add_distrib, perm, ← Finset.mul_sum] at s
    have count : (∑ x : Cube n, if g i x ≠ g i (flipAt j x) then (1 : ℝ) else 0) =
        (sensitiveVertices (g i) j).card := by
      simp [sensitiveVertices, ← Finset.sum_filter]
    rw [count] at s
    change (∑ x : Cube n, k x) ≤ _
    linarith
  have diag (i : Fin n) : (∑ x : Cube n, b i x * b i x) = (2 : ℝ)^n := by
    calc
      _ = ∑ _x : Cube n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x _
        rcases pm x i with hi | hi <;> rcases hsgn i x with hg | hg <;> norm_num [b, hi, hg]
      _ = _ := by simp [Cube]
  have term (i j : Fin n) : (∑ x : Cube n, b i x * b j x) ≤
      (if i = j then (2 : ℝ)^n else 0) + ((sensitiveVertices (g i) j).card : ℝ) := by
    by_cases h : i = j
    · subst j
      rw [diag, if_pos rfl]
      exact le_add_of_nonneg_right (by positivity)
    · simpa [h] using crossBound i j h
  have rescale (i : Fin n) : (2 : ℝ)^n * averageSensitivity (g i) =
      ∑ j : Fin n, ((sensitiveVertices (g i) j).card : ℝ) := by
    unfold averageSensitivity
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  change (∑ x : Cube n, (∑ i : Fin n, b i x)^2) ≤ _
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n, b i x * b j x := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then (2 : ℝ)^n else 0) +
        ((sensitiveVertices (g i) j).card : ℝ)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = _ := by
      rw [mul_add, Finset.mul_sum]
      simp_rw [rescale]
      simp [Finset.sum_add_distrib, mul_comm]



end Problem
