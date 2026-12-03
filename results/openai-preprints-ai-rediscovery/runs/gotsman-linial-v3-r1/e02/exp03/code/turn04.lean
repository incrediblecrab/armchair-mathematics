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


def repBlocksEquiv (k b : ℕ) : Cube (k*b) ≃ (Fin k → Cube b) where
  toFun x j i := x (finProdFinEquiv (j,i))
  invFun w l := w (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
  left_inv x := by funext l; simp
  right_inv w := by funext j i; simp

theorem repBlocks_flip {k b : ℕ} (x : Cube (k*b)) (j : Fin k) (i : Fin b) :
    repBlocksEquiv k b (flipAt (finProdFinEquiv (j,i)) x) =
      Function.update (repBlocksEquiv k b x) j (flipAt i (repBlocksEquiv k b x j)) := by
  funext l m
  by_cases hj : l = j
  · subst l
    by_cases hi : m = i
    · subst m
      simp [repBlocksEquiv, flipAt]
    · simp [repBlocksEquiv, flipAt, hi]
  · simp [repBlocksEquiv, flipAt, hj]

theorem repEdge_iff (z u v t : ℤ) :
    thresholdSign ((↑(z+u) : ℝ) - (t : ℝ)) ≠
      thresholdSign ((↑(z+v) : ℝ) - (t : ℝ)) ↔
      z ∈ Finset.Ico (t - max u v) (t - min u v) := by
  have hs (w : ℤ) : thresholdSign ((w : ℝ) - (t : ℝ)) =
      (if t ≤ w then (1 : ℝ) else -1) := by simp [thresholdSign, sub_nonneg]
  simp only [hs, Finset.mem_Ico]
  split_ifs <;> norm_num <;> omega

theorem repEdge_sites (u v t : ℤ) :
    (Finset.Ico (t - max u v) (t - min u v)).card = (u-v).natAbs := by
  rw [Int.card_Ico]
  omega

theorem repCountSites {Ω : Type*} [Fintype Ω] (S : Ω → ℤ) (A : Finset ℤ) :
    (Finset.univ.filter (fun w => S w ∈ A)).card =
      ∑ z ∈ A, (Finset.univ.filter (fun w => S w = z)).card := by
  classical
  simpa using (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset Ω)
    A S (fun _ => (1 : ℕ))).symm

#check Fin.insertNth
#check Fin.succAbove
#check Fin.insertNthEquiv
#check Equiv.piFinSuccAbove
#check Fin.sum_univ_succAbove
#check Equiv.sum_comp
#check Fintype.sum_prod_type
#check Finset.card_filter



end Problem
