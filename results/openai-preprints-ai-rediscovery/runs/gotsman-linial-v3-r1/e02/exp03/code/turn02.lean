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


noncomputable def repChar {b : ℕ} (s : Finset (Fin b)) (x : Cube b) : ℝ :=
  ∏ i ∈ s, cubeCoord x i

theorem repCoordFlip {b : ℕ} (i j : Fin b) (x : Cube b) :
    cubeCoord (flipAt i x) j = if j = i then -cubeCoord x j else cubeCoord x j := by
  by_cases h : j = i
  · subst j
    cases hx : x i <;> simp [cubeCoord, flipAt, hx]
  · simp [cubeCoord, flipAt, h]

theorem repChar_flip {b : ℕ} (s : Finset (Fin b)) (i : Fin b) (x : Cube b) :
    repChar s (flipAt i x) = if i ∈ s then -repChar s x else repChar s x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [repChar]
  | @insert a s ha ih =>
    simp only [repChar] at ih ⊢
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, repCoordFlip]
    by_cases h : a = i
    · subst a
      simp [ha]
    · by_cases ht : i ∈ s <;> simp [h, Ne.symm h, ht]

theorem repChar_square {b : ℕ} (s : Finset (Fin b)) (x : Cube b) :
    repChar s x * repChar s x = 1 := by
  classical
  unfold repChar
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases hx : x i <;> simp [cubeCoord, hx]

def repFlipEquiv {b : ℕ} (i : Fin b) : Cube b ≃ Cube b :=
  let inv : Function.Involutive (flipAt i) := by
    intro x
    funext j
    by_cases h : j = i
    · subst j
      simp [flipAt]
    · simp [flipAt, h]
  ⟨flipAt i, flipAt i, inv, inv⟩

theorem repChar_orthog {b : ℕ} (s t : Finset (Fin b)) :
    (∑ x : Cube b, repChar s x * repChar t x) =
      if s = t then (2 : ℝ)^b else 0 := by
  classical
  by_cases h : s = t
  · subst t
    simp [repChar_square, Cube]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ s ↔ i ∈ t) := by
      by_contra! hall
      exact h (Finset.ext hall)
    have hneg (x : Cube b) :
        repChar s (flipAt i x) * repChar t (flipAt i x) = -(repChar s x * repChar t x) := by
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [repChar_flip]
    have he := (repFlipEquiv i).sum_comp (fun x => repChar s x * repChar t x)
    change (∑ x : Cube b, repChar s (flipAt i x) * repChar t (flipAt i x)) = _ at he
    simp only [hneg, Finset.sum_neg_distrib] at he
    linarith

noncomputable def repSeries {b : ℕ} (a : Finset (Fin b) → ℝ) (x : Cube b) : ℝ :=
  ∑ s, a s * repChar s x

theorem repMoment {b : ℕ} (a : Finset (Fin b) → ℝ) (s : Finset (Fin b)) :
    (∑ x : Cube b, repSeries a x * repChar s x) = (2 : ℝ)^b * a s := by
  classical
  calc
    _ = ∑ t, a t * (∑ x : Cube b, repChar t x * repChar s x) := by
      simp only [repSeries, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by simp [repChar_orthog, mul_ite, mul_comm]

theorem repParseval {b : ℕ} (a : Finset (Fin b) → ℝ) :
    (∑ x : Cube b, repSeries a x ^ 2) = (2 : ℝ)^b * ∑ s, a s ^ 2 := by
  classical
  have hx (x : Cube b) :
      repSeries a x ^ 2 = ∑ s, a s * (repSeries a x * repChar s x) := by
    rw [pow_two]
    conv_lhs => rhs; unfold repSeries
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  calc
    _ = ∑ x : Cube b, ∑ s, a s * (repSeries a x * repChar s x) :=
      Finset.sum_congr rfl fun x _ => hx x
    _ = ∑ s, a s * ∑ x : Cube b, repSeries a x * repChar s x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [repMoment, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring

noncomputable def repCoef {b : ℕ} (p : MvPolynomial (Fin b) ℝ) (s : Finset (Fin b)) : ℝ :=
  ∑ m ∈ p.support with m.support = s, MvPolynomial.coeff m p

theorem repExp_one {b : ℕ} {p : MvPolynomial (Fin b) ℝ} (hp : IsMultilinear p)
    {m : Fin b →₀ ℕ} (hm : m ∈ p.support) {i : Fin b} (hi : i ∈ m.support) :
    m i = 1 := by
  have hn := Finsupp.mem_support_iff.mp hi
  have hl := hp m hm i
  omega

theorem repCoef_degree {b d : ℕ} {p : MvPolynomial (Fin b) ℝ} (hp : IsMultilinear p)
    (hd : p.totalDegree ≤ d) (s : Finset (Fin b)) (hs : d < s.card) : repCoef p s = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hm
  have hcard : (m.sum fun _ e => e) = m.support.card := by
    unfold Finsupp.sum
    calc
      _ = ∑ _i ∈ m.support, (1 : ℕ) :=
        Finset.sum_congr rfl fun i hi => repExp_one hp hm hi
      _ = _ := by simp
  have hle := MvPolynomial.le_totalDegree hm
  rw [hcard, he] at hle
  omega

theorem repExpansion {b : ℕ} {p : MvPolynomial (Fin b) ℝ} (hp : IsMultilinear p)
    (x : Cube b) : polynomialValue p x = repSeries (repCoef p) x := by
  classical
  have he (m : Fin b →₀ ℕ) (hm : m ∈ p.support) :
      m.prod (fun i e => cubeCoord x i ^ e) = repChar m.support x := by
    unfold Finsupp.prod repChar
    apply Finset.prod_congr rfl
    intro i hi
    rw [repExp_one hp hm hi, pow_one]
  calc
    polynomialValue p x = ∑ m ∈ p.support, MvPolynomial.coeff m p * repChar m.support x := by
      unfold polynomialValue
      conv_lhs => rw [p.as_sum]
      simp only [map_sum, MvPolynomial.eval_monomial]
      apply Finset.sum_congr rfl
      intro m hm
      rw [he m hm]
    _ = ∑ s : Finset (Fin b), ∑ m ∈ p.support with m.support = s,
          MvPolynomial.coeff m p * repChar m.support x := by
      symm
      simpa using (Finset.sum_fiberwise_eq_sum_filter p.support Finset.univ
        (fun m => m.support) (fun m => MvPolynomial.coeff m p * repChar m.support x))
    _ = _ := by
      unfold repSeries
      apply Finset.sum_congr rfl
      intro s _
      rw [repCoef, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      rw [(Finset.mem_filter.mp hm).2]



end Problem
