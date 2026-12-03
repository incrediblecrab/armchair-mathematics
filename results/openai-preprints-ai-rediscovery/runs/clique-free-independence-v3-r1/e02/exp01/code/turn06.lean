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

theorem thinning_inclusion_moment {V : Type*} [DecidableEq V]
    (S B : Finset V) (hBS : B ⊆ S) (q : ℝ) :
    (∑ T ∈ S.powerset, if B ⊆ T then
      q ^ T.card * (1-q) ^ (S \ T).card else 0) = q ^ B.card := by
  classical
  let g : V → ℝ := fun u => if u ∈ B then 0 else 1-q
  have hout (u : V) (hu : u ∈ S \ B) : q + g u = 1 := by
    simp [g, (Finset.mem_sdiff.mp hu).2]
  have hin (u : V) (hu : u ∈ B) : q + g u = q := by simp [g, hu]
  calc
    _ = ∑ T ∈ S.powerset, (∏ _u ∈ T, q) * ∏ u ∈ S \ T, g u := by
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : B ⊆ T
      · have hg : (∏ u ∈ S \ T, g u) = ∏ _u ∈ S \ T, (1-q) := by
          apply Finset.prod_congr rfl
          intro u hu
          exact if_neg (fun hub => (Finset.mem_sdiff.mp hu).2 (h hub))
        simp [h, hg]
      · obtain ⟨x, hxB, hxT⟩ := Finset.not_subset.mp h
        have hx := Finset.mem_sdiff.mpr ⟨hBS hxB, hxT⟩
        have hg : (∏ u ∈ S \ T, g u) = 0 :=
          Finset.prod_eq_zero hx (if_pos hxB)
        simp [h, hg]
    _ = ∏ u ∈ S, (q + g u) := by rw [Finset.prod_add]
    _ = (∏ u ∈ S \ B, (q + g u)) * ∏ u ∈ B, (q + g u) :=
      (Finset.prod_sdiff hBS).symm
    _ = (∏ _u ∈ S \ B, (1 : ℝ)) * ∏ _u ∈ B, q := by
      rw [Finset.prod_congr rfl hout, Finset.prod_congr rfl hin]
    _ = _ := by simp

-- Use singleton blockers to count T, B_v to count surviving vertices,
-- and B_u ∪ B_v on ordered edges to count twice the surviving edges.
theorem thinning_weighted_count {V J : Type*} [DecidableEq V]
    (S : Finset V) (I : Finset J) (B : J → Finset V) (f : J → ℝ)
    (hB : ∀ j ∈ I, B j ⊆ S) (q : ℝ) :
    (∑ T ∈ S.powerset, (q ^ T.card * (1-q) ^ (S \ T).card) *
      ∑ j ∈ I, (if B j ⊆ T then f j else 0)) =
      ∑ j ∈ I, f j * q ^ (B j).card := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← thinning_inclusion_moment S (B j) (hB j hj) q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : B j ⊆ T <;> simp [h, mul_comm]



end Problem
