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

theorem thinning_local_pair_budget {L : Type*} [DecidableEq L]
    (I U V : Finset L) (q : ℝ) (p r j : L → ℝ)
    (hUI : U ⊆ I) (hq : 0 < q)
    (hj : ∀ i ∈ I, 0 ≤ j i)
    (hshared : ∀ i ∈ U ∩ V, j i * q ≤ p i * r i)
    (hother : ∀ i ∈ I, i ∉ U ∩ V → j i ≤ p i * r i) :
    (∏ i ∈ I, j i) ≤ ((∏ i ∈ I, p i) * ∏ i ∈ I, r i) / q^(U ∩ V).card := by
  classical
  have hsub : U ∩ V ⊆ I := fun i hi => hUI (Finset.mem_inter.mp hi).1
  let c := fun i : L => if i ∈ U ∩ V then q else 1
  have hprod : ∏ i ∈ I, c i = q^(U ∩ V).card := by
    rw [← Finset.prod_sdiff hsub]
    have h₁ : ∏ i ∈ I \ (U ∩ V), c i = 1 := Finset.prod_eq_one
      (fun i hi => if_neg (Finset.mem_sdiff.mp hi).2)
    have h₂ : (∏ i ∈ U ∩ V, c i) = ∏ _i ∈ U ∩ V, q := by
      exact Finset.prod_congr rfl (fun i hi => if_pos hi)
    simp [h₁, h₂]
  rw [le_div_iff₀ (pow_pos hq _), ← hprod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i hi
    exact mul_nonneg (hj i hi) (by dsimp [c]; split <;> positivity)
  · intro i hi
    by_cases h : i ∈ U ∩ V
    · simpa only [c, if_pos h] using hshared i h
    · simpa only [c, if_neg h, mul_one] using hother i hi h

theorem thinning_overlap_charge_obstruction {E : Type*} (Z : Finset E)
    (t : E → ℕ) {q p m D s g e : ℝ}
    (hD : 0 < D) (hg : m/2 ≤ g)
    (hp : p = 1/(4*D)) (hs : q*s ≤ m/(32*D)) (he : e ≤ m*D/2)
    (hexchange : g*p ≤ q*s + (e + ∑ a ∈ Z, 1/q^(t a))*p^2) :
    m*D ≤ ∑ a ∈ Z, 1/q^(t a) := by
  subst p
  let z := ∑ a ∈ Z, 1/q^(t a)
  change m*D ≤ z
  change g*(1/(4*D)) ≤ q*s + (e+z)*(1/(4*D))^2 at hexchange
  have hbudget : (m/2)*(1/(4*D)) ≤ m/(32*D) + (m*D/2+z)*(1/(4*D))^2 :=
    (mul_le_mul_of_nonneg_right hg (by positivity)).trans (hexchange.trans
      (add_le_add hs (mul_le_mul_of_nonneg_right (add_le_add he (le_refl z)) (sq_nonneg _))))
  have hid : (m/(32*D) + (m*D/2+z)*(1/(4*D))^2) - (m/2)*(1/(4*D)) =
      (z-m*D)/(16*D^2) := by field_simp <;> ring
  have h : (0 : ℝ) / (16*D^2) ≤ (z-m*D)/(16*D^2) := by
    rw [zero_div]
    linarith only [hbudget, hid]
  have := (div_le_div_iff_of_pos_right (show 0 < 16*D^2 by positivity)).mp h
  linarith

-- Orient each unclashed overlapping edge (x,y) at a light endpoint x,
-- and tag it with a shared light blocker s. For c=(x,s), Y(c) is the
-- common neighborhood. Each neighbor y consumes at most one slot in c.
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
      exact Prod.ext (congrArg Prod.fst h) hef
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



end Problem
