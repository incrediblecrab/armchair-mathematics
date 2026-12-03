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

-- Deterministic step after the joint certificate: x is the independence
-- number of the surviving graph and d is its actual average degree.
theorem thinning_ratio_improves
    {v t x d D n s q A B δ : ℝ}
    (hv : 0 < v) (hx : 0 ≤ x) (hxt : x ≤ t)
    (hd : 0 ≤ d) (hD : 1 < D) (hn : 0 < n) (hs : 0 < s)
    (hq : 0 < q) (hA : 0 < A) (hδ : 0 < δ)
    (hgreedy : v ≤ x * (1 + d))
    (hsmall : 2 * q * s * (1 + D ^ δ) ≤ A)
    (hlinear : A * t ≤ 2 * q * s * v)
    (hproduct : A^2 * t * (v * d) ≤ q * s * B * v^2)
    (hoverlap : q * n * B < δ * D * A^2) :
    x * d / (v * Real.log d) < s * D / (n * Real.log D) := by
  have ht : 0 ≤ t := hx.trans hxt
  have hscale : v ≤ t * (1 + d) :=
    hgreedy.trans (mul_le_mul_of_nonneg_right hxt (by linarith))
  have htpos : 0 < t := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ 1 + d by linarith)
    linarith
  have hdl : D ^ δ ≤ d := by
    have h₁ := mul_le_mul_of_nonneg_right hsmall ht
    have h₂ := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 2*q*s by positivity)
    have h₃ : (2*q*s*t) * (1+D^δ) ≤ (2*q*s*t) * (1+d) := by
      linarith only [h₁, hlinear, h₂]
    have := le_of_mul_le_mul_left h₃ (show 0 < 2*q*s*t by positivity)
    linarith
  have hDpos : 0 < D := by linarith
  have hlogD := Real.log_pos hD
  have hlog : δ * Real.log D ≤ Real.log d := by
    simpa only [Real.log_rpow hDpos] using
      (Real.log_le_log (Real.rpow_pos_of_pos hDpos δ) hdl)
  have hlogd : 0 < Real.log d := lt_of_lt_of_le (mul_pos hδ hlogD) hlog
  have hcancel : (A^2 * (t*d)) * v ≤ (q*s*B*v) * v := by
    linarith only [hproduct]
  have htd := le_of_mul_le_mul_right hcancel hv
  have hxd := mul_le_mul_of_nonneg_right hxt hd
  have hm : A^2 * (x*d) ≤ q*s*B*v :=
    (mul_le_mul_of_nonneg_left hxd (sq_nonneg A)).trans htd
  have hp : (A^2) * (x*d*n) < (A^2) * (δ*D*s*v) := by
    have h₁ := mul_le_mul_of_nonneg_right hm hn.le
    have h₂ := mul_lt_mul_of_pos_right hoverlap (mul_pos hs hv)
    linarith only [h₁, h₂]
  have hstrict := lt_of_mul_lt_mul_left hp (sq_nonneg A)
  rw [div_lt_div_iff₀ (mul_pos hv hlogd) (mul_pos hn hlogD)]
  have h₁ := mul_lt_mul_of_pos_right hstrict hlogD
  have h₂ := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ s*D*v by positivity)
  linarith only [h₁, h₂]

#check SimpleGraph.IsIndepSet
#check SimpleGraph.isIndepSet_iff
#check SimpleGraph.IsIndepSet.card_le_indepNum
#check SimpleGraph.CliqueFree
#check SimpleGraph.IsNClique
#check SimpleGraph.neighborFinset
#check SimpleGraph.commonNeighbors
#check thinning_joint_certificate



end Problem
