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

-- Grid test: D row blockers, D column blockers, and D² outside cells.
-- Every outside edge shares exactly one blocker. These are the resulting
-- exact A and B, not estimates. The two descent hypotheses are incompatible.
theorem grid_moments_obstruct_descent {D q δ : ℝ} (hD : 8 ≤ D)
    (hq : 0 < q) (hq' : q ≤ 1)
    (hsmall : 2*q*(2*D)*(1+D^δ) ≤ D^2*q^2) :
    ¬ q*(D^2+2*D)*(D^2*(D-2)*q^3) < δ*D*(D^2*q^2)^2 := by
  intro hbad
  have hDpos : 0 < D := by linarith
  have hcancel : (D^2-4)*(D^3*q^4) < (δ*D^2)*(D^3*q^4) := by
    linarith only [hbad]
  have hδ := lt_of_mul_lt_mul_right hcancel (show 0 ≤ D^3*q^4 by positivity)
  have hc : (4*(1+D^δ))*(q*D) ≤ (D*q)*(q*D) := by
    linarith only [hsmall]
  have hupper := le_of_mul_le_mul_right hc (mul_pos hq hDpos)
  have hDq : D*q ≤ D := by simpa using mul_le_mul_of_nonneg_left hq' hDpos.le
  have hlog := Real.log_pos (show 1 < D by linarith)
  have hlog' := Real.log_le_sub_one_of_pos hDpos
  have hgap : (1-δ)*Real.log D ≤ 1/2 := by
    by_cases h : δ ≤ 1
    · have h₁ := mul_le_mul_of_nonneg_left (show Real.log D ≤ D by linarith)
          (sub_nonneg.mpr h)
      have h₂ : (1-δ)*D ≤ 1/2 := by
        apply le_of_mul_le_mul_right (a := D)
        · nlinarith only [hδ, hD]
        · exact hDpos
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg (show 1-δ ≤ 0 by linarith) hlog.le
      linarith
  have hexp := Real.add_one_le_exp ((δ-1)*Real.log D)
  have hf : 1/2 ≤ Real.exp ((δ-1)*Real.log D) := by linarith
  have hid : D^δ = D * Real.exp ((δ-1)*Real.log D) := by
    rw [Real.rpow_def_of_pos hDpos]
    conv_lhs => rw [show Real.log D * δ = Real.log D + (δ-1)*Real.log D by ring]
    rw [Real.exp_add, Real.exp_log hDpos]
  rw [hid] at hupper
  nlinarith only [mul_le_mul_of_nonneg_left hf hDpos.le, hupper, hDq, hDpos]

#check SimpleGraph.IsRegularOfDegree
#check SimpleGraph.degree_eq_card_neighborSet
#check SimpleGraph.neighborFinset_eq_filter
#check Fintype.card_congr
#check SimpleGraph.IsIndepSet.mono



end Problem
