import GaussianThermometry.Statement

/-!
# The scalar inequality Γ(a) + Γ(b) ≤ (4 − 2√2)(a + b)² for a, b ≥ 1

This is the second inequality of Eq. (S20) (Proposition 1, page 16). With s = √2 the proof splits
on the ratio b/a, using only Γ ≤ 2ν² and Γ ≤ (ν + 1)²:
* (s − 1)a ≤ b ≤ (s + 1)a: k(a + b)² − 2a² − 2b² = −(2s − 2)(b − (s + 1)a)(b − (s − 1)a) ≥ 0;
* b ≥ (s + 1)a: k(a + b)² − 2a² − (b + 1)² ≥ 0, with equality at (a, b) = (1, 1 + √2);
* a ≥ (s + 1)b: the same with a and b exchanged.

From it, with dd(ν) = max{0, Γ(ν)/k − ν²}: dd(a) + dd(b) ≤ 2ab and Γ(ν) ≤ k(ν² + dd(ν)).
-/

namespace GaussianThermometry

lemma sqrt2_facts : Real.sqrt 2 ^ 2 = 2 ∧ 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨h2, ?_, ?_⟩ <;> nlinarith

lemma k_pos : 0 < 4 - 2 * Real.sqrt 2 := by
  obtain ⟨_, _, h⟩ := sqrt2_facts; linarith

lemma k_le_two : 4 - 2 * Real.sqrt 2 ≤ 2 := by
  obtain ⟨_, h, _⟩ := sqrt2_facts; linarith

lemma Γ_le_left (ν : ℝ) : Γ ν ≤ 2 * ν ^ 2 := min_le_left _ _

lemma Γ_le_right (ν : ℝ) : Γ ν ≤ (ν + 1) ^ 2 := min_le_right _ _

lemma Γ_pos {ν : ℝ} (h : 1 ≤ ν) : 0 < Γ ν := lt_min (by nlinarith) (by nlinarith)

lemma Γ_one : Γ 1 = 2 := by norm_num [Γ]

lemma caseA {s a b : ℝ} (hs : s ^ 2 = 2) (hs1 : 1 < s) (h1 : (s - 1) * a ≤ b)
    (h2 : b ≤ (s + 1) * a) : 2 * a ^ 2 + 2 * b ^ 2 ≤ (4 - 2 * s) * (a + b) ^ 2 := by
  have key : (4 - 2 * s) * (a + b) ^ 2 - 2 * a ^ 2 - 2 * b ^ 2
      = (2 * s - 2) * ((b - (s - 1) * a) * ((s + 1) * a - b)) := by
    linear_combination (2 * a ^ 2 * s - 2 * a ^ 2 - 4 * a * b) * hs
  have hp : 0 ≤ (2 * s - 2) * ((b - (s - 1) * a) * ((s + 1) * a - b)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith

lemma caseB {s a b : ℝ} (hs : s ^ 2 = 2) (hs1 : 1 < s) (hs2 : s < 3 / 2) (ha : 1 ≤ a)
    (hb : (s + 1) * a ≤ b) : 2 * a ^ 2 + (b + 1) ^ 2 ≤ (4 - 2 * s) * (a + b) ^ 2 := by
  have ht : 0 ≤ b - (s + 1) * a := by linarith
  have hu : 0 ≤ (s + 1) * a - 1 - s := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ s + 1) (by linarith : (0 : ℝ) ≤ a - 1)
    linarith [this]
  have hsum : 0 ≤ b + (s + 1) * a := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ s + 1) (by linarith : (0 : ℝ) ≤ a)
    linarith
  have hka : 1 ≤ (4 - 2 * s) * a := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 2 * s - 1) (by linarith : (0 : ℝ) ≤ a - 1)
    nlinarith
  have hE : 0 ≤ (3 - 2 * s) * (b + (s + 1) * a) + 2 * (4 - 2 * s) * a - 2 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - 2 * s) hsum
    nlinarith
  have key : (4 - 2 * s) * (a + b) ^ 2 - 2 * a ^ 2 - (b + 1) ^ 2
      = ((s + 1) * a - 1 - s) ^ 2 + 2 * s * ((s + 1) * a - 1 - s)
        + (b - (s + 1) * a) * ((3 - 2 * s) * (b + (s + 1) * a) + 2 * (4 - 2 * s) * a - 2) := by
    linear_combination (1 - 6 * a ^ 2 - 2 * a ^ 2 * s) * hs
  have h1 := mul_nonneg ht hE
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * s) hu
  have h3 := sq_nonneg ((s + 1) * a - 1 - s)
  linarith

/-- Eq. (S20), second inequality: Γ(a) + Γ(b) ≤ (4 − 2√2)(a + b)² for a, b ≥ 1. -/
theorem Γ_add_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Γ a + Γ b ≤ (4 - 2 * Real.sqrt 2) * (a + b) ^ 2 := by
  obtain ⟨hs, hs1, hs2⟩ := sqrt2_facts
  set s := Real.sqrt 2
  rcases le_or_gt ((s + 1) * a) b with h | h
  · have := caseB hs hs1 hs2 ha h
    linarith [Γ_le_left a, Γ_le_right b]
  rcases le_or_gt ((s + 1) * b) a with h' | h'
  · have := caseB hs hs1 hs2 hb h'
    rw [add_comm b a] at this
    linarith [Γ_le_left b, Γ_le_right a]
  · have e : (s - 1) * ((s + 1) * b) = b := by linear_combination b * hs
    have h1 : (s - 1) * a ≤ b := by
      have := mul_le_mul_of_nonneg_left h'.le (by linarith : (0 : ℝ) ≤ s - 1)
      linarith
    have := caseA hs hs1 h1 h.le
    linarith [Γ_le_left a, Γ_le_left b]

/-- dd(ν) = max{0, Γ(ν)/k − ν²} with k = 4 − 2√2. -/
noncomputable def dd (ν : ℝ) : ℝ := max 0 (Γ ν / (4 - 2 * Real.sqrt 2) - ν ^ 2)

lemma dd_nonneg (ν : ℝ) : 0 ≤ dd ν := le_max_left _ _

lemma f_add_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Γ a / (4 - 2 * Real.sqrt 2) - a ^ 2) + (Γ b / (4 - 2 * Real.sqrt 2) - b ^ 2) ≤ 2 * a * b := by
  have hk := k_pos
  have h := Γ_add_le ha hb
  have e : Γ a / (4 - 2 * Real.sqrt 2) + Γ b / (4 - 2 * Real.sqrt 2)
      = (Γ a + Γ b) / (4 - 2 * Real.sqrt 2) := (add_div _ _ _).symm
  have h' : (Γ a + Γ b) / (4 - 2 * Real.sqrt 2) ≤ (a + b) ^ 2 := by
    rw [div_le_iff₀ hk]; linarith
  nlinarith

lemma f_one_nonneg : 0 ≤ Γ 1 / (4 - 2 * Real.sqrt 2) - 1 ^ 2 := by
  rw [Γ_one, one_pow, sub_nonneg, le_div_iff₀ k_pos]
  linarith [k_le_two]

/-- dd(a) + dd(b) ≤ 2ab for a, b ≥ 1. -/
theorem dd_add_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : dd a + dd b ≤ 2 * a * b := by
  have hab := f_add_le ha hb
  have ha1 := f_add_le (le_refl 1) ha
  have hb1 := f_add_le (le_refl 1) hb
  have h1 := f_one_nonneg
  have hab' : 0 ≤ (a - 1) * b := mul_nonneg (by linarith) (by linarith)
  have hba' : 0 ≤ (b - 1) * a := mul_nonneg (by linarith) (by linarith)
  unfold dd
  rcases le_total (Γ a / (4 - 2 * Real.sqrt 2) - a ^ 2) 0 with h2 | h2 <;>
    rcases le_total (Γ b / (4 - 2 * Real.sqrt 2) - b ^ 2) 0 with h3 | h3 <;>
    simp only [max_eq_left, max_eq_right, h2, h3] <;> nlinarith

/-- Γ(ν) ≤ k(ν² + dd(ν)). -/
theorem Γ_le_k_mul (ν : ℝ) : Γ ν ≤ (4 - 2 * Real.sqrt 2) * (ν ^ 2 + dd ν) := by
  have hk := k_pos
  have h : Γ ν / (4 - 2 * Real.sqrt 2) - ν ^ 2 ≤ dd ν := le_max_right _ _
  have e : Γ ν = (4 - 2 * Real.sqrt 2) * (Γ ν / (4 - 2 * Real.sqrt 2)) := by
    field_simp
  have := mul_le_mul_of_nonneg_left (by linarith : Γ ν / (4 - 2 * Real.sqrt 2) ≤ ν ^ 2 + dd ν)
    hk.le
  linarith

end GaussianThermometry
