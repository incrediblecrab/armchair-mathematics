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


noncomputable def rbDir (z : ℝ) : ℝ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

theorem rbDir_neg (z : ℝ) : rbDir (-z) = -rbDir z := by
  rcases lt_trichotomy z 0 with h | h | h <;> simp [rbDir, h, h.le, *] <;> linarith

theorem rbDir_abs (z : ℝ) : z * rbDir z = |z| := by
  rcases lt_trichotomy z 0 with h | h | h
  · simp [rbDir, h, h.le, abs_of_neg h]
  · simp [h]
  · simp [rbDir, h, abs_of_pos h]

theorem rbCross (u v t : ℝ) :
    (thresholdSign (u-t) - thresholdSign (v-t)) * rbDir (u-v) =
      if thresholdSign (u-t) ≠ thresholdSign (v-t) then 2 else 0 := by
  by_cases hu : t ≤ u <;> by_cases hv : t ≤ v
  · simp [thresholdSign, sub_nonneg, hu, hv]
  · have h : 0 < u-v := by linarith
    norm_num [thresholdSign, sub_nonneg, hu, hv, rbDir, h]
  · have h : u-v < 0 := by linarith
    norm_num [thresholdSign, sub_nonneg, hu, hv, rbDir, h, not_lt.mpr h.le]
  · simp [thresholdSign, sub_nonneg, hu, hv]

def rbFlip {b : ℕ} (i : Fin b) : Cube b ≃ Cube b :=
  let inv : Function.Involutive (flipAt i) := by
    intro x
    funext j
    by_cases h : j = i
    · subst j
      simp [flipAt]
    · simp [flipAt, h]
  ⟨flipAt i, flipAt i, inv, inv⟩

noncomputable def rbEdge {b : ℕ} (q : Cube b → ℝ) (i : Fin b) (x : Cube b) : ℝ :=
  rbDir (q x - q (flipAt i x))

noncomputable def rbScore {b : ℕ} (q : Cube b → ℝ) (x : Cube b) : ℝ :=
  ∑ i, rbEdge q i x

theorem rbEdge_pair {b : ℕ} (q F : Cube b → ℝ) (i : Fin b) :
    2 * ∑ x, F x * rbEdge q i x =
      ∑ x, (F x - F (flipAt i x)) * rbEdge q i x := by
  have inv (x : Cube b) : flipAt i (flipAt i x) = x := (rbFlip i).left_inv x
  have ha (x : Cube b) : rbEdge q i (flipAt i x) = -rbEdge q i x := by
    unfold rbEdge
    rw [inv, ← neg_sub, rbDir_neg]
  have he := (rbFlip i).sum_comp (fun x => F x * rbEdge q i x)
  change (∑ x, F (flipAt i x) * rbEdge q i (flipAt i x)) = _ at he
  simp only [ha, mul_neg, Finset.sum_neg_distrib] at he
  simp only [sub_mul, Finset.sum_sub_distrib]
  linarith

theorem rbScore_centered {b : ℕ} (q : Cube b → ℝ) : ∑ x, rbScore q x = 0 := by
  classical
  unfold rbScore
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have he := rbEdge_pair q (fun _ => 1) i
  simpa using he

theorem rbScore_cov {b : ℕ} (q : Cube b → ℝ) :
    2 * ∑ x, q x * rbScore q x = ∑ i, ∑ x, |q x - q (flipAt i x)| := by
  classical
  unfold rbScore
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Finset.mul_sum, rbEdge, rbDir_abs] using rbEdge_pair q q i

theorem rbScore_influence {b : ℕ} (q : Cube b → ℝ) (t : ℝ) :
    averageSensitivity (fun x => thresholdSign (q x - t)) =
      (∑ x, thresholdSign (q x - t) * rbScore q x) / (2 : ℝ)^b := by
  classical
  let F (x : Cube b) := thresholdSign (q x - t)
  have he (i : Fin b) : (∑ x, F x * rbEdge q i x) = ((sensitiveVertices F i).card : ℝ) := by
    have hh := rbEdge_pair q F i
    change 2 * ∑ x, F x * rbEdge q i x =
      ∑ x, (thresholdSign (q x-t) - thresholdSign (q (flipAt i x)-t)) *
        rbDir (q x - q (flipAt i x)) at hh
    simp only [rbCross] at hh
    change 2 * ∑ x, F x * rbEdge q i x =
      ∑ x, (if F x ≠ F (flipAt i x) then (2 : ℝ) else 0) at hh
    rw [← Finset.sum_filter] at hh
    simp only [Finset.sum_const, nsmul_eq_mul] at hh
    unfold sensitiveVertices
    linarith
  change (∑ i, ((sensitiveVertices F i).card : ℝ) / (2 : ℝ)^b) =
    (∑ x, F x * rbScore q x) / (2 : ℝ)^b
  rw [← Finset.sum_div]
  simp only [← he, rbScore, Finset.mul_sum]
  rw [Finset.sum_comm]

def rbBlock {k b : ℕ} (x : Cube (k*b)) (j : Fin k) : Cube b :=
  fun i => x (finProdFinEquiv (j,i))

noncomputable def rbTotal {k b : ℕ} (q : Cube b → ℝ) (x : Cube (k*b)) : ℝ :=
  ∑ j : Fin k, q (rbBlock x j)

theorem rbBlock_flip {k b : ℕ} (x : Cube (k*b)) (j l : Fin k) (i : Fin b) :
    rbBlock (flipAt (finProdFinEquiv (j,i)) x) l =
      if l = j then flipAt i (rbBlock x l) else rbBlock x l := by
  by_cases hj : l = j
  · subst l
    funext m
    by_cases hi : m = i
    · subst m
      simp [rbBlock, flipAt]
    · simp [rbBlock, flipAt, hi]
  · funext m
    simp [rbBlock, flipAt, hj]

theorem rbBlock_diff {k b : ℕ} (q : Cube b → ℝ) (x : Cube (k*b)) (j : Fin k) (i : Fin b) :
    rbTotal q x - rbTotal q (flipAt (finProdFinEquiv (j,i)) x) =
      q (rbBlock x j) - q (flipAt i (rbBlock x j)) := by
  classical
  unfold rbTotal
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [rbBlock_flip]
  · intro l _ hl
    simp [rbBlock_flip, hl]
  · simp

theorem rbTotal_score {k b : ℕ} (q : Cube b → ℝ) (x : Cube (k*b)) :
    rbScore (rbTotal q) x = ∑ j : Fin k, rbScore q (rbBlock x j) := by
  classical
  unfold rbScore
  rw [← finProdFinEquiv.sum_comp (fun i => rbEdge (rbTotal q) i x), Fintype.sum_prod_type]
  simp only [rbEdge, rbBlock_diff]



end Problem
