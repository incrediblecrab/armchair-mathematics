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

-- One strict linear budget gives a single realization with BOTH a lower
-- average degree and a lower normalized ratio. No positivity assumption
-- on the expected edge count is needed.
theorem thinning_linear_descent {ι : Type*} (I : Finset ι)
    (w v t x d : ι → ℝ) {a b δ D n s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hD : 1 < D)
    (hn : 0 < n) (hs : 0 < s)
    (hfloor : 1 + D^δ ≤ a) (hcap : 1 ≤ b*D)
    (htarget : n ≤ 4*a*b*δ*s*D)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hv : ∀ i ∈ I, 0 ≤ v i)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hxt : ∀ i ∈ I, x i ≤ t i)
    (hd : ∀ i ∈ I, 0 ≤ d i)
    (hgreedy : ∀ i ∈ I, v i ≤ x i*(1+d i))
    (hbudget : (∑ i ∈ I, w i*(a*t i + b*(v i*d i))) < ∑ i ∈ I, w i*v i) :
    ∃ i ∈ I, 0 < v i ∧ D^δ < d i ∧ d i < D ∧
      x i*d i/(v i*Real.log (d i)) < s*D/(n*Real.log D) := by
  classical
  have hex : ∃ i ∈ I, a*t i + b*(v i*d i) < v i := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (h i hi) (hw i hi)))) hbudget
  obtain ⟨i, hi, hlin⟩ := hex
  have ht := (hx i hi).trans (hxt i hi)
  have hat := mul_nonneg ha.le ht
  have hbz := mul_nonneg hb.le (mul_nonneg (hv i hi) (hd i hi))
  have hvi : 0 < v i := lt_of_le_of_lt (add_nonneg hat hbz) hlin
  have hDpos : 0 < D := by linarith
  have hlarge : D^δ < d i := by
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_left
      (show 1+d i ≤ a by linarith only [h, hfloor]) ht
    have h₂ := mul_le_mul_of_nonneg_right (hxt i hi)
      (show 0 ≤ 1+d i by linarith [hd i hi])
    linarith only [hgreedy i hi, h₁, h₂, hlin, hbz]
  have hbd : b*d i < 1 := by
    apply lt_of_mul_lt_mul_right (a := v i) _ hvi.le
    linarith only [hat, hlin]
  have hsmall : d i < D := by
    apply lt_of_mul_lt_mul_left (hbd.trans_le hcap) hb.le
  have hprod : 4*a*b*(x i*d i) < v i := by
    have hsq := mul_self_lt_mul_self (add_nonneg hat hbz) hlin
    have hp : (4*a*b*(t i*d i))*v i < (v i)*(v i) := by
      nlinarith only [hsq, sq_nonneg (a*t i-b*(v i*d i))]
    have h := lt_of_mul_lt_mul_right hp hvi.le
    have h' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hxt i hi) (hd i hi))
      (show 0 ≤ 4*a*b by positivity)
    exact h'.trans_lt h
  have hlogD := Real.log_pos hD
  have hlog : δ*Real.log D ≤ Real.log (d i) := by
    simpa only [Real.log_rpow hDpos] using
      Real.log_le_log (Real.rpow_pos_of_pos hDpos δ) hlarge.le
  have hlogd := (mul_pos hδ hlogD).trans_le hlog
  refine ⟨i, hi, hvi, hlarge, hsmall, ?_⟩
  rw [div_lt_div_iff₀ (mul_pos hvi hlogd) (mul_pos hn hlogD)]
  have h₁ := mul_le_mul_of_nonneg_right htarget (mul_nonneg (hx i hi) (hd i hi))
  have h₂ := mul_lt_mul_of_pos_right hprod (show 0 < δ*s*D by positivity)
  have h₃ : n*(x i*d i) < v i*(δ*s*D) := by linarith only [h₁,h₂]
  have h₄ := mul_lt_mul_of_pos_right h₃ hlogD
  have h₅ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ v i*s*D by positivity)
  linarith only [h₄,h₅]

-- For a good vertex with b ≤ k blockers, add an independent private
-- coin of probability q^(k-b). All good vertices then have marginal q^k.
-- Overlap is now the ONLY source of variation in joint edge marginals.
theorem thinning_equalized_edge {L : Type*} [DecidableEq L]
    (U V : Finset L) (k : ℕ) (hU : U.card ≤ k) (hV : V.card ≤ k) {q : ℝ}
    (hq : 0 < q) :
    q^(U ∪ V).card * q^(k-U.card) * q^(k-V.card) =
      (q^k)^2 / q^(U ∩ V).card := by
  rw [eq_div_iff (pow_pos hq _).ne', ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  have := Finset.card_union_add_card_inter U V
  omega



end Problem
