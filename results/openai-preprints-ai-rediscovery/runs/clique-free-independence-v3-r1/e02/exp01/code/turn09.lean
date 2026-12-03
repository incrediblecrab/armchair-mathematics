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

theorem thinning_product_mass {L : Type*} [Fintype L] [DecidableEq L]
    {Ω : L → Type*} [∀ i, Fintype (Ω i)]
    (w f : (i : L) → Ω i → ℝ) :
    (∑ ω : (i : L) → Ω i, (∏ i, w i (ω i)) * ∏ i, f i (ω i)) =
      ∏ i, ∑ a, w i a * f i a := by
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => w i a * f i a)).symm

theorem thinning_disjoint_product_mass {L : Type*} [Fintype L] [DecidableEq L]
    {Ω : L → Type*} [∀ i, Fintype (Ω i)]
    (w f g : (i : L) → Ω i → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hdis : ∀ i, (∀ a, f i a = 1) ∨ (∀ a, g i a = 1)) :
    (∑ ω : (i : L) → Ω i,
      (∏ i, w i (ω i)) * ((∏ i, f i (ω i)) * ∏ i, g i (ω i))) =
      (∏ i, ∑ a, w i a * f i a) * ∏ i, ∑ a, w i a * g i a := by
  calc
    _ = ∑ ω : (i : L) → Ω i,
        (∏ i, w i (ω i)) * ∏ i, (f i (ω i) * g i (ω i)) := by
      simp only [Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a, w i a * (f i a * g i a) :=
      thinning_product_mass w (fun i a => f i a * g i a)
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rcases hdis i with h | h <;> simp [h, hw]

-- Integrate the deterministic repair inequality over independent local
-- masks. E need only contain the edges not repaired by any shared mask.
-- Private coordinates may be included to equalize acceptance probabilities.
theorem thinning_mask_exchange_budget {L U : Type*}
    [Fintype L] [DecidableEq L] {Ω : L → Type*} [∀ i, Fintype (Ω i)]
    (w : (i : L) → Ω i → ℝ) (f : U → (i : L) → Ω i → ℝ)
    (I : Finset U) (E : Finset (U × U)) (s : ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hnorm : ∀ i, ∑ a, w i a = 1)
    (hdis : ∀ e ∈ E, ∀ i, (∀ a, f e.1 i a = 1) ∨ (∀ a, f e.2 i a = 1)) :
    let W := fun (ω : (i : L) → Ω i) => ∏ i, w i (ω i)
    let X := fun (u : U) (ω : (i : L) → Ω i) => ∏ i, f u i (ω i)
    let p := fun u => ∏ i, ∑ a, w i a * f u i a
    (∀ ω, (∑ u ∈ I, X u ω) ≤ s + ∑ e ∈ E, X e.1 ω * X e.2 ω) →
      (∑ u ∈ I, p u) ≤ s + ∑ e ∈ E, p e.1 * p e.2 := by
  classical
  intro W X p hd
  have hW : ∑ ω, W ω = 1 := by
    simpa [W, hnorm] using thinning_product_mass w (fun _ _ => (1 : ℝ))
  have hm (u : U) : ∑ ω, W ω * X u ω = p u := thinning_product_mass w (f u)
  have he (e : U × U) (he : e ∈ E) :
      ∑ ω, W ω * (X e.1 ω * X e.2 ω) = p e.1 * p e.2 :=
    thinning_disjoint_product_mass w (f e.1) (f e.2) hnorm (hdis e he)
  calc
    _ = ∑ ω, W ω * ∑ u ∈ I, X u ω := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => (hm u).symm)
    _ ≤ ∑ ω, W ω * (s + ∑ e ∈ E, X e.1 ω * X e.2 ω) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hd ω) (Finset.prod_nonneg (fun i _ => hw i (ω i)))
    _ = _ := by
      simp_rw [mul_add, Finset.mul_sum]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hW, one_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl he



end Problem
