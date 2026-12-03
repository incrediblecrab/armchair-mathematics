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


noncomputable def aaErrors {A : Type*} [Fintype A] (f g : A → ℝ) : ℕ := by
  classical
  exact ∑ x : A, if f x ≠ g x then 1 else 0

noncomputable def aaPairs {A : Type*} [Fintype A] (e : A ≃ A)
    (f : A → ℝ) (v : ℝ) : ℕ := by
  classical
  exact ∑ x : A, if f x = v ∧ f (e x) = v then 1 else 0

theorem aa_pair_charge {A : Type*} [Fintype A] (e : A ≃ A)
    (f g : A → ℝ) (v : ℝ) (hg : ∀ x, ¬ (g x = v ∧ g (e x) = v)) :
    aaPairs e f v ≤ 2 * aaErrors f g := by
  classical
  let D : A → ℕ := fun x => if f x ≠ g x then 1 else 0
  have he : (∑ x : A, D (e x)) = ∑ x : A, D x := e.sum_comp D
  calc
    aaPairs e f v ≤ ∑ x : A, (D x + D (e x)) := by
      unfold aaPairs
      apply Finset.sum_le_sum
      intro x _
      by_cases hp : f x = v ∧ f (e x) = v
      · simp only [if_pos hp]
        by_cases h₁ : f x = g x
        · have h₂ : f (e x) ≠ g (e x) := by
            intro hh
            exact hg x ⟨h₁.symm.trans hp.1, hh.symm.trans hp.2⟩
          simp [D, h₁, h₂]
        · simp [D, h₁]
      · simp [hp]
    _ = 2 * aaErrors f g := by
      rw [Finset.sum_add_distrib, he, two_mul]
      rfl

theorem aa_antipodal_bound {A : Type*} [Fintype A] (e : A ≃ A)
    (f h : A → ℝ) (b : ℝ) (hh : ∀ x, h x + h (e x) = 2 * b) :
    min (aaPairs e f (-1)) (aaPairs e f 1) ≤
      2 * aaErrors f (fun x => thresholdSign (h x)) := by
  by_cases hb : 0 ≤ b
  · apply (min_le_left _ _).trans
    apply aa_pair_charge
    intro x ⟨h₁, h₂⟩
    have hn (t : ℝ) (ht : thresholdSign t = -1) : t < 0 := by
      by_contra! h
      norm_num [thresholdSign, h] at ht
    linarith [hn _ h₁, hn _ h₂, hh x]
  · apply (min_le_right _ _).trans
    apply aa_pair_charge
    intro x ⟨h₁, h₂⟩
    have hn (t : ℝ) (ht : thresholdSign t = 1) : 0 ≤ t := by
      by_contra h
      norm_num [thresholdSign, h] at ht
    linarith [hn _ h₁, hn _ h₂, hh x]

def aaOpp (k : ℕ) : Cube k ≃ Cube k where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; exact Bool.not_not _
  right_inv x := by funext i; exact Bool.not_not _

theorem aa_affine_obstruction {k : ℕ} (f : Cube k → ℝ)
    (b : ℝ) (a : Fin k → ℝ) :
    min (aaPairs (aaOpp k) f (-1)) (aaPairs (aaOpp k) f 1) ≤
      2 * aaErrors f (fun x => thresholdSign (b + ∑ i, a i * cubeCoord x i)) := by
  apply aa_antipodal_bound (aaOpp k) f _ b
  intro x
  have h (i : Fin k) : cubeCoord (aaOpp k x) i = -cubeCoord x i := by
    change (if !(x i) then (1 : ℝ) else -1) = -(if x i then 1 else -1)
    cases x i <;> norm_num
  simp_rw [h, mul_neg, Finset.sum_neg_distrib]
  ring



end Problem
