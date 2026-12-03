import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)


-- from e01/library/l00
namespace Problem

theorem overlay_choose_product (a b k l : ℕ) :
    a.choose k * b.choose l ≤ (a + b).choose (k + l) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _)
    (show (k, l) ∈ Finset.HasAntidiagonal.antidiagonal (k + l) by simp)

end Problem

-- from e01/library/l01
namespace Problem

theorem wheel6_choose_tiles (m : ℕ) :
    (Nat.choose 120 39)^m ≤ (120*m).choose (39*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (overlay_choose_product _ _ _ _)

end Problem

-- from e01/library/l02
namespace Problem

set_option maxRecDepth 16384 in
theorem wheel6_exponential_certificate (m : ℕ) (hm : m ≠ 0) :
    3^m * (3025 : ℕ)^(40*m) <
      2^m * 24^(78*m) * (120*m).choose (39*m) := by
  have ht : 3 * (3025 : ℕ)^40 < 2 * 24^78 * Nat.choose 120 39 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 39 ≤ 120)]
    decide
  calc
    _ = (3 * (3025 : ℕ)^40)^m := by simp only [mul_pow, pow_mul]
    _ < (2 * 24^78 * Nat.choose 120 39)^m :=
      (Nat.pow_lt_pow_iff_left hm).mpr ht
    _ = 2^m * 24^(78*m) * (Nat.choose 120 39)^m := by
      simp only [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (wheel6_choose_tiles m)

end Problem

-- from e01/library/l03
namespace Problem

theorem overlay_coeff_bound (p : Polynomial ℕ) (s t : ℕ) :
    p.coeff s * t^s ≤ p.eval t := by
  by_cases hs : s ∈ p.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (f := fun j => p.coeff j * t^j)
      (fun _ _ => Nat.zero_le _) hs
  · have hz : p.coeff s = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hs
    simp [hz]

end Problem

-- from e01/library/l04
namespace Problem

noncomputable def wheel6Q : Polynomial ℕ :=
  1 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 * Polynomial.X^2

theorem wheel6_first_moment_numerator (m : ℕ) (hm : m ≠ 0) :
    3^m * ((wheel6Q^(20*m)).coeff (39*m))^2 <
      2^m * (120*m).choose (39*m) := by
  have hv : wheel6Q.eval 24 = 3025 := by norm_num [wheel6Q]
  have hc := overlay_coeff_bound (wheel6Q^(20*m)) (39*m) 24
  rw [Polynomial.eval_pow, hv] at hc
  have hs := pow_le_pow_left' hc 2
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show 39*m*2 = 78*m by omega, show 20*m*2 = 40*m by omega] at hs
  have h := (Nat.mul_le_mul_left (3^m) hs).trans_lt
    (wheel6_exponential_certificate m hm)
  by_contra! hbad
  have hrev := Nat.mul_le_mul_right (24^(78*m)) hbad
  exact (not_lt_of_ge hrev)
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

end Problem

-- from e01/library/l05
namespace Problem

theorem wheel6_first_moment_rate (m : ℕ) (hm : m ≠ 0) :
    (((wheel6Q^(20*m)).coeff (39*m) : ℚ)^2) /
      ((120*m).choose (39*m) : ℚ) < (2/3 : ℚ)^m := by
  have hn : 0 < (120*m).choose (39*m) := Nat.choose_pos (by omega)
  have hden : (0 : ℚ) < ((120*m).choose (39*m) : ℚ) := by exact_mod_cast hn
  have h3 : 0 < (3 : ℚ)^m := by positivity
  rw [div_pow, div_lt_div_iff₀ hden h3, mul_comm _ ((3 : ℚ)^m)]
  exact_mod_cast wheel6_first_moment_numerator m hm

end Problem

-- v counts surviving vertices, z counts twice the surviving edges, and
-- t counts retained members of the original maximum independent set.
theorem thinning_joint_certificate {ι : Type*} (I : Finset ι)
    (w v t z : ι → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i ∈ I, 0 < w i)
    (ht : ∀ i ∈ I, 0 ≤ t i) (hz : ∀ i ∈ I, 0 ≤ z i)
    (hV : 0 < ∑ i ∈ I, w i * v i)
    (hbudget :
      a * (∑ i ∈ I, w i * t i) + b * (∑ i ∈ I, w i * z i) ≤
        ∑ i ∈ I, w i * v i) :
    ∃ i ∈ I, 0 < v i ∧ a * t i ≤ v i ∧ b * z i ≤ v i ∧
      4 * a * b * t i * z i ≤ (v i)^2 := by
  classical
  have hmass : (∑ i ∈ I, w i * (a * t i + b * z i)) ≤
      ∑ i ∈ I, w i * v i := by
    calc
      _ = ∑ i ∈ I, (a * (w i * t i) + b * (w i * z i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by
        simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hbudget
  have hsome : ∃ j ∈ I, 0 < v j := by
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (hw i hi).le (hn i hi))) hV
  obtain ⟨j, hj, hjv⟩ := hsome
  have hwitness : ∃ i ∈ I, 0 < v i ∧ a * t i + b * z i ≤ v i := by
    by_contra! hn
    have hle (i : ι) (hi : i ∈ I) : v i ≤ a * t i + b * z i := by
      by_cases hp : 0 < v i
      · exact (hn i hi hp).le
      · exact (le_of_not_gt hp).trans
          (add_nonneg (mul_nonneg ha.le (ht i hi)) (mul_nonneg hb.le (hz i hi)))
    exact (not_lt_of_ge hmass) (Finset.sum_lt_sum
      (fun i hi => mul_le_mul_of_nonneg_left (hle i hi) (hw i hi).le)
      ⟨j, hj, mul_lt_mul_of_pos_left (hn j hj hjv) (hw j hj)⟩)
  obtain ⟨i, hi, hvi, hlin⟩ := hwitness
  have hat := mul_nonneg ha.le (ht i hi)
  have hbz := mul_nonneg hb.le (hz i hi)
  refine ⟨i, hi, hvi, by linarith, by linarith, ?_⟩
  nlinarith only [sq_nonneg (a * t i - b * z i),
    mul_nonneg (sub_nonneg.mpr hlin) (add_nonneg hvi.le (add_nonneg hat hbz))]



end Problem
