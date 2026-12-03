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

-- On g eligible vertices, equalize each marginal to p. Let M be the sum
-- of q^(-overlap) over ORDERED eligible edges. The three expected counts
-- in thinning_linear_descent are then q*s, p^2*M, and g*p.
theorem thinning_overlap_parameters {n D s g p q δ M : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hs : 0 < s) (hg : 0 < g)
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ)
    (hfloor : (1 + D^δ)*(2*q*s) ≤ g*p)
    (hcap : 2*g*p*δ ≤ q*n)
    (hoverlap : q*n*M < δ*g^2*D) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ 1 + D^δ ≤ a ∧ 1 ≤ b*D ∧
      n = 4*a*b*δ*s*D ∧ a*(q*s) + b*(p^2*M) < g*p := by
  let a := g*p/(2*q*s)
  let b := q*n/(2*g*p*δ*D)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨a,b,ha,hb,(le_div_iff₀ (by positivity : 0 < 2*q*s)).mpr hfloor,?_,?_,?_⟩
  · calc
      (1 : ℝ) ≤ q*n/(2*g*p*δ) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact hcap
      _ = b*D := by dsimp [b]; field_simp <;> ring
  · dsimp [a,b]
    field_simp <;> ring
  · have h₁ : a*(q*s) = g*p/2 := by dsimp [a]; field_simp <;> ring
    have h₂ : b*(p^2*M) < g*p/2 := by
      calc
        _ = (q*n*M*p)/(2*g*δ*D) := by dsimp [b]; field_simp <;> ring
        _ < _ := by
          rw [div_lt_iff₀ (by positivity)]
          linarith only [mul_lt_mul_of_pos_right hoverlap hp]
    linarith only [h₁,h₂]

-- A single shared blocker is exactly neutral at the threshold. Only
-- multiply-covered edges can compensate for the deficit on disjoint ones.
theorem thinning_overlap_tail_identity {J : Type*} (I : Finset J)
    (t : J → ℕ) {q : ℝ} (hq : 0 < q) :
    q*(∑ i ∈ I, 1/q^(t i)) =
      (I.card : ℝ) - (1-q)*((I.filter (fun i => t i = 0)).card : ℝ) +
        ∑ i ∈ I with 2 ≤ t i, (q/q^(t i)-1) := by
  classical
  have hz : (∑ i ∈ I, if t i = 0 then 1-q else 0) =
      ((I.filter (fun i => t i = 0)).card : ℝ)*(1-q) := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ i ∈ I, ((1 : ℝ) - (if t i = 0 then 1-q else 0) +
            (if 2 ≤ t i then q/q^(t i)-1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h₀ : t i = 0
      · simp [h₀]
      · by_cases h₁ : t i = 1
        · simp [h₁, hq.ne', div_eq_mul_inv]
        · have h₂ : 2 ≤ t i := by omega
          rw [if_neg h₀, if_pos h₂]
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hz, Finset.sum_filter]
      simp [mul_comm]

theorem thinning_nondescent_tail_budget {J : Type*} (I : Finset J)
    (t : J → ℕ) {q n g D δ : ℝ} (hq : 0 < q) (hn : 0 < n)
    (hedges : (I.card : ℝ) ≤ g*D)
    (hfail : δ*g^2*D ≤ q*n*(∑ i ∈ I, 1/q^(t i))) :
    (1-q)*((I.filter (fun i => t i = 0)).card : ℝ) ≤
      (g*D - δ*g^2*D/n) + ∑ i ∈ I with 2 ≤ t i, (q/q^(t i)-1) := by
  have h : δ*g^2*D/n ≤ q*(∑ i ∈ I, 1/q^(t i)) := by
    rw [div_le_iff₀ hn]
    linarith only [hfail]
  linarith only [hedges, h, thinning_overlap_tail_identity I t hq]



end Problem
