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

-- If both endpoints impose a common-neighbor mask at the same blocker,
-- the edge cannot survive. Otherwise their pivot tests use disjoint
-- coordinates; only the thinning of their shared blockers is correlated.
theorem thinning_unclashed_pair {L : Type*} [DecidableEq L]
    (U V : Finset L) (q x y : ℝ) :
    (q ^ (U ∪ V).card * (x*y)) * q ^ (U ∩ V).card =
      (q ^ U.card * x) * (q ^ V.card * y) := by
  calc
    _ = q ^ ((U ∪ V).card + (U ∩ V).card) * (x*y) := by rw [pow_add]; ring
    _ = _ := by rw [Finset.card_union_add_card_inter, pow_add]; ring

-- Every vertex considered has at most K blockers. Impose a pivot test
-- only at blockers where the local degree is at least D*q^K/(2*K).
-- The estimate is uniform, so a private coin can lower it further to p.
theorem thinning_pivot_floor (K b h : ℕ) {q : ℝ} (hb : b ≤ K) (hh : h ≤ K)
    (hq : 0 < q) (hq' : q ≤ 1) (hK : 1 ≤ (2*K : ℝ))
    (hscale : q*(2*K : ℝ) ≤ 1) :
    q ^ (K*(K+2)) ≤ q ^ b * (q ^ K / (2*K : ℝ)) ^ h := by
  have hc : 0 < (2*K : ℝ) := by linarith
  have hr : q ^ (K+1) ≤ q ^ K / (2*K : ℝ) := by
    rw [le_div_iff₀ hc, pow_succ]
    have := mul_le_mul_of_nonneg_left hscale (pow_nonneg hq.le K)
    linarith only [this]
  have hr' : q ^ K / (2*K : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hc, one_mul]
    exact (pow_le_one₀ hq.le hq' : q ^ K ≤ 1).trans hK
  calc
    _ = q ^ K * (q ^ (K+1)) ^ K := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ q ^ b * (q ^ K / (2*K : ℝ)) ^ K := by
      exact mul_le_mul (pow_le_pow_of_le_one hq.le hq' hb)
        (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) hr' hh) (by positivity)

-- m counts all outside vertices, g counts those with at most K blockers.
-- e counts disjoint-blocker edges and z counts unclashed overlapping edges.
-- Assign each such overlapping edge to a light endpoint-blocker incidence:
-- there are at most m*K incidences, each of local degree < D*q^K/(2*K).
theorem thinning_light_edge_budget {m D g s K q e z : ℝ} (k : ℕ)
    (hm : 0 < m) (hD : 0 < D) (hq : 0 < q) (hK : 0 < K)
    (hg : m/2 ≤ g) (hs : s ≤ K*m/(2*D)) (hqs : q*K ≤ 1/16)
    (he : e ≤ m*D/2) (hz : z ≤ m*(K*(D*q^k/(2*K)))) :
    q*s + (e + z/q^k)*(1/(4*D))^2 < g*(1/(4*D)) := by
  have hpk : 0 < q^k := pow_pos hq k
  have hz' : z / q^k ≤ m*D/2 := by
    rw [div_le_iff₀ hpk]
    calc
      z ≤ _ := hz
      _ = _ := by field_simp; ring
  have hs' : q*s ≤ m/(32*D) := by
    have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hs) hq.le
    have h₂ := mul_le_mul_of_nonneg_right hqs hm.le
    rw [le_div_iff₀ (by positivity)]
    linarith only [h₁, h₂]
  have hE := mul_le_mul_of_nonneg_right (add_le_add he hz')
    (sq_nonneg (1/(4*D)))
  have hG := mul_le_mul_of_nonneg_right hg (show 0 ≤ 1/(4*D) by positivity)
  have hstrict : m/(32*D) + (m*D/2+m*D/2)*(1/(4*D))^2 <
      (m/2)*(1/(4*D)) := by
    field_simp
    positivity
  exact ((add_le_add hs' hE).trans_lt hstrict).trans_le hG



end Problem
