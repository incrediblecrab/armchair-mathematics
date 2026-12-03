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


noncomputable def aaCount {A : Type*} [Fintype A] (q : A → Prop) : ℕ := by
  classical
  exact ∑ x : A, if q x then 1 else 0

noncomputable def aaErrors {A : Type*} [Fintype A] (f g : A → ℝ) : ℕ := by
  classical
  exact ∑ x : A, if f x ≠ g x then 1 else 0

theorem aa_charge {A : Type*} [Fintype A] (e : A ≃ A)
    (f g : A → ℝ) (q : A → Prop) (v : ℝ)
    (hf : ∀ x, q x → f x = v ∧ f (e x) = v)
    (hg : ∀ x, ¬ (g x = v ∧ g (e x) = v)) :
    aaCount q ≤ 2 * aaErrors f g := by
  classical
  let D : A → ℕ := fun x => if f x ≠ g x then 1 else 0
  have he : (∑ x : A, D (e x)) = ∑ x : A, D x := e.sum_comp D
  calc
    aaCount q ≤ ∑ x : A, (D x + D (e x)) := by
      unfold aaCount
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : q x
      · simp only [if_pos hx]
        obtain ⟨hl, hr⟩ := hf x hx
        by_cases h₁ : f x = g x
        · have h₂ : f (e x) ≠ g (e x) := by
            intro hh
            exact hg x ⟨h₁.symm.trans hl, hh.symm.trans hr⟩
          simp [D, h₁, h₂]
        · simp [D, h₁]
      · simp [hx]
    _ = 2 * aaErrors f g := by
      rw [Finset.sum_add_distrib, he, two_mul]
      rfl

theorem aaCount_mono {A : Type*} [Fintype A] {q q' : A → Prop}
    (h : ∀ x, q x → q' x) : aaCount q ≤ aaCount q' := by
  classical
  unfold aaCount
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : q x
  · simp [hx, h x hx]
  · simp [hx]

theorem aa_many {A : Type*} [Fintype A] (q : A → Prop) (L : ℕ) (s : A → ℕ)
    (h : ∀ x, q x → L ≤ s x) : aaCount q * L ≤ ∑ x, s x := by
  classical
  unfold aaCount
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : q x
  · simpa only [if_pos hx, one_mul] using h x hx
  · simp [hx]

def aaOpp (k : ℕ) : Cube k ≃ Cube k where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; exact Bool.not_not _
  right_inv x := by funext i; exact Bool.not_not _

theorem aaCoord_opp {k : ℕ} (x : Cube k) (i : Fin k) :
    cubeCoord (aaOpp k x) i = -cubeCoord x i := by
  change (if !(x i) then (1 : ℝ) else -1) = -(if x i then 1 else -1)
  cases x i <;> norm_num

noncomputable def aaSum {k : ℕ} (x : Cube k) : ℝ := ∑ i, cubeCoord x i

theorem aaSum_opp {k : ℕ} (x : Cube k) : aaSum (aaOpp k x) = -aaSum x := by
  simp only [aaSum, aaCoord_opp, Finset.sum_neg_distrib]

noncomputable def aaBand {k : ℕ} (u r : ℝ) (x : Cube k) : ℝ :=
  thresholdSign ((u + aaSum x)^2 - r^2)

theorem aaBand_inner {k : ℕ} {u r : ℝ} {x : Cube k}
    (h : |u| + |aaSum x| < r) : aaBand u r x = -1 := by
  have hl := lt_of_le_of_lt (abs_add_le u (aaSum x)) h
  have hs := mul_self_lt_mul_self (abs_nonneg (u + aaSum x)) hl
  have hn : ¬ 0 ≤ (u + aaSum x)^2 - r^2 := by
    nlinarith [sq_abs (u + aaSum x)]
  simp [aaBand, thresholdSign, hn]

theorem aaBand_outer {k : ℕ} {u r : ℝ} {x : Cube k} (hr : 0 ≤ r)
    (h : r + |u| ≤ |aaSum x|) : aaBand u r x = 1 := by
  have ht : |aaSum x| ≤ |u + aaSum x| + |u| := by
    have H := abs_add_le (u + aaSum x) (-u)
    simpa only [add_neg_cancel_comm, abs_neg] using H
  have hl : r ≤ |u + aaSum x| := by linarith
  have hs := mul_self_le_mul_self hr hl
  have hp : 0 ≤ (u + aaSum x)^2 - r^2 := by
    nlinarith [sq_abs (u + aaSum x)]
  simp [aaBand, thresholdSign, hp]

theorem aa_band_obstruction {k : ℕ} (u r b : ℝ) (hr : 0 ≤ r) (a : Fin k → ℝ) :
    min (aaCount (fun x : Cube k => |u| + |aaSum x| < r))
        (aaCount (fun x : Cube k => r + |u| ≤ |aaSum x|)) ≤
      2 * aaErrors (aaBand u r)
        (fun x => thresholdSign (b + ∑ i, a i * cubeCoord x i)) := by
  let h (x : Cube k) := b + ∑ i, a i * cubeCoord x i
  have hp (x : Cube k) : h x + h (aaOpp k x) = 2 * b := by
    simp only [h, aaCoord_opp, mul_neg, Finset.sum_neg_distrib]
    ring
  by_cases hb : 0 ≤ b
  · apply (min_le_left _ _).trans
    apply aa_charge (aaOpp k) _ _ _ (-1)
    · intro x hx
      exact ⟨aaBand_inner hx, aaBand_inner (by
        simpa only [aaSum_opp, abs_neg] using hx)⟩
    · intro x ⟨h₁, h₂⟩
      have hn (t : ℝ) (ht : thresholdSign t = -1) : t < 0 := by
        by_contra! h'
        norm_num [thresholdSign, h'] at ht
      linarith [hn (h x) h₁, hn (h (aaOpp k x)) h₂, hp x]
  · apply (min_le_right _ _).trans
    apply aa_charge (aaOpp k) _ _ _ 1
    · intro x hx
      exact ⟨aaBand_outer hr hx, aaBand_outer hr (by
        simpa only [aaSum_opp, abs_neg] using hx)⟩
    · intro x ⟨h₁, h₂⟩
      have hn (t : ℝ) (ht : thresholdSign t = 1) : 0 ≤ t := by
        by_contra h'
        norm_num [thresholdSign, h'] at ht
      linarith [hn (h x) h₁, hn (h (aaOpp k x)) h₂, hp x]

theorem aa_conditional_band_obstruction (k l : ℕ) (r t : ℝ) (hr : 0 ≤ r)
    (b : Cube l → ℝ) (a : Cube l → Fin k → ℝ) :
    aaCount (fun y : Cube l => |aaSum y| ≤ t) *
      min (aaCount (fun x : Cube k => t + |aaSum x| < r))
          (aaCount (fun x : Cube k => r + t ≤ |aaSum x|)) ≤
      2 * ∑ y : Cube l, aaErrors (aaBand (aaSum y) r)
        (fun x => thresholdSign (b y + ∑ i, a y i * cubeCoord x i)) := by
  rw [Finset.mul_sum]
  apply aa_many
  intro y hy
  apply le_trans _ (aa_band_obstruction (aaSum y) r (b y) hr (a y))
  apply min_le_min
  · apply aaCount_mono
    intro x hx
    exact lt_of_le_of_lt (add_le_add_left hy _) hx
  · apply aaCount_mono
    intro x hx
    exact le_trans (add_le_add_right hy _) hx



end Problem
