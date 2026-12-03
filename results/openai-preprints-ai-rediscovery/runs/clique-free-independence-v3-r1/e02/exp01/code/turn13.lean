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

theorem thinning_light_slot_charge {V : Type*} [DecidableEq V]
    (Z C : Finset (V × V)) (tag : V × V → V) (Y : V × V → Finset V)
    (t : V × V → ℕ) (k : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hc : ∀ e ∈ Z, (e.1, tag e) ∈ C)
    (hy : ∀ e ∈ Z, e.2 ∈ Y (e.1, tag e))
    (ht : ∀ e ∈ Z, t e ≤ k) :
    (∑ e ∈ Z, 1 / q^(t e)) ≤ (∑ c ∈ C, ((Y c).card : ℝ)) / q^k := by
  classical
  let slot : V × V → V × V := fun e => (e.1, tag e)
  have hcard (c : V × V) :
      (Z.filter (fun e => slot e = c)).card ≤ (Y c).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨heZ, hec⟩ := Finset.mem_filter.mp he
      exact hec ▸ hy e heZ
    · intro e he f hf hef
      have h := (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
      have hfst := congrArg (fun c : V × V => c.1) h
      exact Prod.ext hfst hef
  calc
    _ = ∑ c ∈ C, ∑ e ∈ Z with slot e = c, 1 / q^(t e) :=
      (Finset.sum_fiberwise_of_maps_to (g := slot) hc _).symm
    _ ≤ ∑ c ∈ C, ((Y c).card : ℝ) / q^k := by
      apply Finset.sum_le_sum
      intro c _
      calc
        _ ≤ ∑ _e ∈ Z.filter (fun e => slot e = c), 1 / q^k := by
          apply Finset.sum_le_sum
          intro e he
          exact one_div_le_one_div_of_le (pow_pos hq _) (pow_le_pow_of_le_one
            hq.le hq' (ht e (Finset.mem_filter.mp he).1))
        _ = ((Z.filter (fun e => slot e = c)).card : ℝ) / q^k := by
          simp [div_eq_mul_inv]
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard c) (pow_pos hq _).le
    _ = _ := by rw [Finset.sum_div]

-- A maximum independent set gives Hall's condition on every independent
-- outside family, hence in particular on each common neighborhood N(v,s).
-- Look for the precise matching API to extract distinct replacement blockers.
#check Finset.all_card_le_biUnion_card_iff_existsInjective
#check Finset.card_image_of_injective
#check Finset.card_le_card_of_injOn
#check Finset.mem_biUnion
#check Function.Embedding.coe_injective



end Problem
