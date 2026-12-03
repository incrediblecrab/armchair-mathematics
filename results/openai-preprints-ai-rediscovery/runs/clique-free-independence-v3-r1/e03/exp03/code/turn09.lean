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

-- from e02/library/l00
theorem thinning_equalized_edge {L : Type*} [DecidableEq L]
    (U V : Finset L) (k : ℕ) (hU : U.card ≤ k) (hV : V.card ≤ k) {q : ℝ}
    (hq : 0 < q) :
    q^(U ∪ V).card * q^(k-U.card) * q^(k-V.card) =
      (q^k)^2 / q^(U ∩ V).card := by
  rw [eq_div_iff (pow_pos hq _).ne', ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  have := Finset.card_union_add_card_inter U V
  omega

namespace LinkWindow

private theorem soften {L μ h : ℝ} (hh : 0 ≤ h)
    (ent : ∀ x : ℝ, L ≤ μ*x + h*Real.log (1 + Real.exp (-x))) (x : ℝ) :
    L ≤ μ*x + h*Real.exp (-x) := by
  have he : 1 + Real.exp (-x) ≤ Real.exp (Real.exp (-x)) := by
    linarith [Real.add_one_le_exp (Real.exp (-x))]
  have hl := Real.log_le_log (show 0 < 1 + Real.exp (-x) by positivity) he
  rw [Real.log_exp] at hl
  linarith only [ent x, mul_le_mul_of_nonneg_left hl hh]

theorem marked_size {L μ h M ε : ℝ} (hL : 0 < L) (hh : 0 ≤ h)
    (hM : 0 < M) (hμ : μ ≤ M) (hε : ε ≤ 1)
    (ent : ∀ x : ℝ, L ≤ μ*x + h*Real.log (1 + Real.exp (-x))) :
    ε * L * Real.exp ((1-ε)*L/M) ≤ h := by
  let x := (1-ε)*L/M
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (sub_nonneg.mpr hε) hL.le) hM.le
  have hMx : M*x = (1-ε)*L := by dsimp [x]; field_simp
  have hmx := mul_le_mul_of_nonneg_right hμ hx
  rw [hMx] at hmx
  have hb := soften hh ent x
  have hc : ε*L ≤ h*Real.exp (-x) := by linarith
  have hd := mul_le_mul_of_nonneg_right hc (Real.exp_pos x).le
  simpa [Real.exp_neg, mul_assoc, (Real.exp_pos x).ne', x] using hd

theorem scored_link {D t Z μ h α : ℝ}
    (ht : 0 < t) (hZ : 1 < Z) (hh : 0 ≤ h) (hμ : 0 ≤ μ) (hD : μ ≤ D)
    (score : D + Z*μ ≤ t*(1+Z))
    (ind : α * Real.log 2 ≤ Real.log Z)
    (ent : ∀ x : ℝ, Real.log Z ≤ μ*x + h*Real.log (1 + Real.exp (-x))) :
    D/t-1 ≤ Z ∧ μ ≤ t ∧
      α * Real.log 2 * Real.exp (Real.log Z / (2*t)) ≤ 2*h := by
  have hz : 0 ≤ Z := by linarith
  have hd : D ≤ (1+Z)*t := by nlinarith only [score, mul_nonneg hz hμ]
  have hm : μ ≤ t := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0 < 1+Z by linarith)
    nlinarith only [hp, hD, score]
  refine ⟨by linarith only [(div_le_iff₀ ht).mpr hd], hm, ?_⟩
  have hs := marked_size (Real.log_pos hZ) hh ht hm
    (by norm_num : (1/2 : ℝ) ≤ 1) ent
  have he : (1 - (1/2 : ℝ))*Real.log Z/t = Real.log Z/(2*t) := by
    field_simp <;> ring
  rw [he] at hs
  have hi := mul_le_mul_of_nonneg_right ind (Real.exp_pos (Real.log Z/(2*t))).le
  nlinarith only [hi, hs]

theorem ramsey_entropy_cost {L μ h C ε : ℝ} (p : ℕ)
    (hL : 0 < L) (hh : 0 ≤ h) (hC : 0 < C) (hε : 0 < ε)
    (cap : h ≤ C * L^(p+1))
    (ent : ∀ x : ℝ, L ≤ μ*x + h*Real.log (1 + Real.exp (-x))) :
    (1-ε)*L ≤ μ*((p : ℝ)*Real.log L + Real.log (C/ε)) := by
  let a := (C/ε)*L^p
  have ha : 0 < a := mul_pos (div_pos hC hε) (pow_pos hL p)
  have he : Real.exp (-Real.log a) = a⁻¹ := by rw [Real.exp_neg, Real.exp_log ha]
  have hc : h*a⁻¹ ≤ ε*L := by
    rw [← div_eq_mul_inv, div_le_iff₀ ha]
    calc
      h ≤ C * L^(p+1) := cap
      _ = ε*L*a := by dsimp [a]; rw [pow_succ]; field_simp <;> ring
  have hb := soften hh ent (Real.log a)
  rw [he] at hb
  have hx : Real.log a = (p : ℝ)*Real.log L + Real.log (C/ε) := by
    dsimp [a]
    rw [Real.log_mul (div_pos hC hε).ne' (pow_pos hL p).ne', Real.log_pow, add_comm]
  rw [hx] at hb
  linarith

theorem ramsey_entropy_window {L μ h C M : ℝ} (p : ℕ)
    (hL : 0 < L) (hh : 0 ≤ h) (hC : 0 < C)
    (hM : 0 < M) (hμ : 0 ≤ μ) (hm : μ ≤ M)
    (cap : h ≤ C * L^(p+1))
    (ent : ∀ x : ℝ, L ≤ μ*x + h*Real.log (1 + Real.exp (-x))) :
    L ≤ 4*M*((p : ℝ)*Real.log (4*((p : ℝ)+1)*M) + Real.log (2*C)) := by
  have hb := ramsey_entropy_cost p hL hh hC (by norm_num : (0 : ℝ) < 1/2) cap ent
  have h2 : C/(1/2) = 2*C := by ring
  rw [h2] at hb
  have hu : 0 ≤ (p : ℝ)*Real.log L + Real.log (2*C) := by
    by_contra! hn
    have he := mul_nonpos_of_nonneg_of_nonpos hμ hn.le
    linarith only [hb, he, hL]
  have hc := hb.trans (mul_le_mul_of_nonneg_right hm hu)
  let A := 4*((p : ℝ)+1)*M
  have hA : 0 < A := by dsimp [A]; positivity
  have hl : Real.log L ≤ Real.log A + L/A := by
    have he := Real.add_one_le_exp (Real.log (L/A))
    rw [Real.exp_log (div_pos hL hA), Real.log_div hL.ne' hA.ne'] at he
    linarith
  have hw := mul_le_mul_of_nonneg_left hl (show 0 ≤ M*(p : ℝ) by positivity)
  have hr : M*(p : ℝ)*(L/A) ≤ L/4 := by
    rw [← mul_div_assoc, div_le_iff₀ hA]
    dsimp [A]
    nlinarith only [mul_nonneg hL.le hM.le]
  change L ≤ 4*M*((p : ℝ)*Real.log A + Real.log (2*C))
  nlinarith only [hc, hw, hr]

end LinkWindow



end Problem
