/-
Pending (December 19, 2026): Question 1.1 of Morales and Siqueira, arXiv:2612.19584v1 (is every Galois conjugate of a Misiurewicz point a Misiurewicz point?), answered no at (p, q) = (5, 4) and for every odd p ≥ 7 with q = p − 1. Compiled on lean-sandbox.yml (runs 50543827750, 50548524007, standard axioms; planted defects fail). NOT YET a result: independent review and novelty pass under way. By Claude Opus 5.5.
-/
import Mathlib

/-!
# Frozen statement (Claude Opus 5.5, December 19, 2026): Question 1.1 of arXiv:2612.19584v1

Morales–Siqueira, "Misiurewicz points of algebraic correspondences", Question 1.1, first sentence:
"Is every Galois conjugate of a Misiurewicz point a Misiurewicz point?"

Paper's definitions (Section 1.1): for p > q ≥ 1 the correspondence f_c sends z to every w with
(w - c)^q = z^p ("w is an image of z"). "A sequence of points z_i for which z_{i+1} is an image of z_i is a
forward orbit of the correspondence. The orbit is bounded if its points belong to a compact subset of the plane."
Definition 1.2: "A parameter a ∈ ℂ is a Misiurewicz point if, under the correspondence f_a, the critical point 0
has exactly one bounded forward orbit and this orbit is strictly preperiodic: it is eventually periodic, but not
periodic." Galois conjugate (Section 4.2): "a root of the minimal polynomial of a over ℚ".

The claimed answer is NO, at (p, q) = (5, 4): a = (ζ^3 - 1)^4 (a tip, Theorem A(2)) is a Misiurewicz point and its
Galois conjugate a' = (ζ - 1)^4 is not, where ζ = exp(2πi/5).

The definitions below must not be changed by the proof files; a proof file copies this block verbatim.
-/

open Complex Polynomial

namespace Misiurewicz

/-- `w` is an image of `z` under the correspondence `(w - c)^q = z^p` (paper, (1.1)). -/
def IsImage (p q : ℕ) (c z w : ℂ) : Prop := (w - c) ^ q = z ^ p

/-- A forward orbit of the critical point `0` under `f_c`: it starts at `0` and each term is an image of the previous one. -/
def IsCriticalOrbit (p q : ℕ) (c : ℂ) (u : ℕ → ℂ) : Prop :=
  u 0 = 0 ∧ ∀ n, IsImage p q c (u n) (u (n + 1))

/-- Bounded: all points lie in a compact subset of ℂ, equivalently in some closed disk about 0. -/
def OrbitBounded (u : ℕ → ℂ) : Prop := ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R

/-- Eventually periodic. -/
def EventuallyPeriodic (u : ℕ → ℂ) : Prop := ∃ l n : ℕ, 0 < n ∧ ∀ j, l ≤ j → u (j + n) = u j

/-- Periodic (from the start). -/
def IsPeriodicSeq (u : ℕ → ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ ∀ j, u (j + n) = u j

/-- Definition 1.2: exactly one bounded forward orbit of the critical point, and it is strictly preperiodic. -/
def IsMisiurewicz (p q : ℕ) (a : ℂ) : Prop :=
  (∃! u : ℕ → ℂ, IsCriticalOrbit p q a u ∧ OrbitBounded u) ∧
  ∀ u : ℕ → ℂ, IsCriticalOrbit p q a u → OrbitBounded u → EventuallyPeriodic u ∧ ¬ IsPeriodicSeq u

/-- The primitive fifth root of unity used throughout. -/
noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

/-! ## Helper lemmas (Claude Opus 5.5, December 19, 2026) -/

lemma sqn (w : ℂ) : ‖w‖ ^ 2 = normSq w := by
  first
  | exact Complex.sq_norm w
  | exact (Complex.normSq_eq_norm_sq w).symm

lemma pow4_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 4 ≤ b ^ 4 := by
  have h2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  have h3 : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith [mul_le_mul h2 h2 h3 (by nlinarith)]

lemma fourth_root {t s : ℂ} (h : t ^ 4 = s ^ 4) :
    t = s ∨ t = -s ∨ t = I * s ∨ t = -(I * s) := by
  have h0 : (t - s) * (t + s) * (t - I * s) * (t + I * s) = 0 := by
    linear_combination h - (t ^ 2 - s ^ 2) * s ^ 2 * I_sq
  rcases mul_eq_zero.1 h0 with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · left; linear_combination h3
      · right; left; linear_combination h3
    · right; right; left; linear_combination h2
  · right; right; right; linear_combination h1

lemma norm_le_three {w : ℂ} (h : normSq w ≤ 9) : ‖w‖ ≤ 3 := by
  have := sqn w
  nlinarith [norm_nonneg w]

lemma I_mul_pow_four (s : ℂ) : (I * s) ^ 4 = s ^ 4 := by
  have : (I * s) ^ 4 = (I ^ 2) ^ 2 * s ^ 4 := by ring
  rw [this, I_sq]; ring

lemma zeta_prim : IsPrimitiveRoot ζ 5 := by
  have h := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  first
  | (unfold ζ; exact_mod_cast h)
  | (simpa [ζ] using h)
  | (unfold ζ; convert h using 2; push_cast; ring)

lemma zeta_pow5 : ζ ^ 5 = 1 := zeta_prim.pow_eq_one

lemma zeta_eq : ζ = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
  unfold ζ; congr 1; push_cast; ring

lemma zeta_re : ζ.re = Real.cos (2 * Real.pi / 5) := by
  first
  | rw [zeta_eq, Complex.exp_ofReal_mul_I_re]
  | (rw [zeta_eq, Complex.exp_re]; simp)

lemma zeta_im : ζ.im = Real.sin (2 * Real.pi / 5) := by
  first
  | rw [zeta_eq, Complex.exp_ofReal_mul_I_im]
  | (rw [zeta_eq, Complex.exp_im]; simp)

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_lo : (223 / 100 : ℝ) ≤ Real.sqrt 5 := by
  nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]

lemma sqrt5_hi : Real.sqrt 5 ≤ 224 / 100 := by
  nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]

lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination (1 / 8 : ℝ) * sqrt5_sq

lemma zeta_re_val : ζ.re = (Real.sqrt 5 - 1) / 4 := by rw [zeta_re, cos_two_pi_div_five]

lemma zeta_im_pos : 0 < ζ.im := by
  rw [zeta_im]
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

lemma zeta_norm : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
  rw [zeta_re, zeta_im]; exact Real.cos_sq_add_sin_sq _

lemma theta_re : (ζ ^ 3).re = -(1 + Real.sqrt 5) / 4 := by
  have hr : (ζ ^ 3).re = ζ.re ^ 3 - 3 * ζ.re * ζ.im ^ 2 := by
    rw [show ζ ^ 3 = ζ * ζ * ζ by ring]; simp only [mul_re, mul_im]; ring
  have hs2 : ζ.im ^ 2 = 1 - ζ.re ^ 2 := by linarith [zeta_norm]
  rw [hr, hs2, zeta_re_val]
  linear_combination ((Real.sqrt 5 - 3) / 16) * sqrt5_sq

lemma theta_norm : (ζ ^ 3).re ^ 2 + (ζ ^ 3).im ^ 2 = 1 := by
  rw [show ζ ^ 3 = ζ * ζ * ζ by ring]; simp only [mul_re, mul_im]
  linear_combination ((ζ.re ^ 2 + ζ.im ^ 2) ^ 2 + (ζ.re ^ 2 + ζ.im ^ 2) + 1) * zeta_norm

lemma theta_pow5 : (ζ ^ 3) ^ 5 = 1 := by
  rw [← pow_mul, show 3 * 5 = 5 * 3 by norm_num, pow_mul, zeta_pow5, one_pow]

lemma zeta_integral : IsIntegral ℚ ζ := by
  first
  | exact (zeta_prim.isIntegral (by norm_num)).tower_top
  | exact ⟨X ^ 5 - C 1, monic_X_pow_sub_C 1 (by norm_num), by simp [zeta_pow5]⟩

lemma a_integral : IsIntegral ℚ ((ζ ^ 3 - 1) ^ 4) :=
  ((zeta_integral.pow 3).sub isIntegral_one).pow 4

lemma galois : aeval ((ζ - 1) ^ 4) (minpoly ℚ ((ζ ^ 3 - 1) ^ 4)) = 0 := by
  have hp := zeta_prim
  have hp2 : IsPrimitiveRoot (ζ ^ 2) 5 := hp.pow_of_coprime 2 (by norm_num)
  have h23 : (ζ ^ 2) ^ 3 = ζ := by
    rw [← pow_mul, show 2 * 3 = 5 + 1 by norm_num, pow_add, zeta_pow5, one_mul, pow_one]
  have hg1 : aeval ζ (((X : ℚ[X]) ^ 3 - 1) ^ 4) = (ζ ^ 3 - 1) ^ 4 := by simp
  have hg2 : aeval (ζ ^ 2) (((X : ℚ[X]) ^ 3 - 1) ^ 4) = (ζ - 1) ^ 4 := by simp [h23]
  have h1 : aeval ζ ((minpoly ℚ ((ζ ^ 3 - 1) ^ 4)).comp (((X : ℚ[X]) ^ 3 - 1) ^ 4)) = 0 := by
    rw [aeval_comp, hg1]; exact minpoly.aeval ℚ _
  obtain ⟨q, hq⟩ := minpoly.dvd ℚ ζ h1
  have hmin : minpoly ℚ (ζ ^ 2) = minpoly ℚ ζ := by
    first
    | rw [← cyclotomic_eq_minpoly_rat hp2 (by norm_num), ← cyclotomic_eq_minpoly_rat hp (by norm_num)]
    | rw [← cyclotomic_eq_minpoly_rat hp2, ← cyclotomic_eq_minpoly_rat hp]
  have h2 : aeval (ζ ^ 2) ((minpoly ℚ ((ζ ^ 3 - 1) ^ 4)).comp (((X : ℚ[X]) ^ 3 - 1) ^ 4)) = 0 := by
    rw [hq, map_mul, ← hmin, minpoly.aeval, zero_mul]
  rwa [aeval_comp, hg2] at h2

lemma escape {c z w : ℂ} (hc : ‖c‖ ≤ 27 / 2) (hz : 20 ≤ ‖z‖) (hw : (w - c) ^ 4 = z ^ 5) :
    ‖z‖ + 6 ≤ ‖w‖ := by
  have h1 : ‖w - c‖ ^ 4 = ‖z‖ ^ 5 := by rw [← norm_pow, ← norm_pow, hw]
  have hz0 : 0 < ‖z‖ := by linarith
  have h4 : 0 < ‖z‖ ^ 4 := pow_pos hz0 4
  have h2 : 2 * ‖z‖ ≤ ‖w - c‖ := by
    by_contra hlt
    push_neg at hlt
    have h5 : ‖w - c‖ ^ 4 ≤ (2 * ‖z‖) ^ 4 := pow4_le (norm_nonneg _) hlt.le
    have e3 : ‖z‖ ^ 4 * 20 ≤ ‖z‖ ^ 4 * ‖z‖ := mul_le_mul_of_nonneg_left hz h4.le
    nlinarith
  have h3 : ‖w - c‖ ≤ ‖w‖ + ‖c‖ := norm_sub_le w c
  linarith

lemma orbit_unbounded {c : ℂ} (hc : ‖c‖ ≤ 27 / 2) {u : ℕ → ℂ} (hu : IsCriticalOrbit 5 4 c u)
    {N : ℕ} (hN : 20 ≤ ‖u N‖) : ¬ OrbitBounded u := by
  have key : ∀ k : ℕ, 20 + 6 * (k : ℝ) ≤ ‖u (N + k)‖ := by
    intro k
    induction k with
    | zero => simpa using hN
    | succ k ih =>
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk : 20 ≤ ‖u (N + k)‖ := by linarith
      have hi : (u (N + k + 1) - c) ^ 4 = (u (N + k)) ^ 5 := hu.2 (N + k)
      have := escape hc hk hi
      have e : N + (k + 1) = N + k + 1 := by omega
      rw [e]
      push_cast
      linarith
  rintro ⟨R, hR⟩
  obtain ⟨k, hk⟩ := exists_nat_gt R
  have h1 := key k
  have h2 := hR (N + k)
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

lemma branchA (θ : ℂ) (hx1 : θ.re ≤ -4 / 5) (hn : θ.re ^ 2 + θ.im ^ 2 = 1) (w : ℂ)
    (hw : (w - (θ - 1) ^ 4) ^ 4 = ((θ - 1) ^ 4) ^ 5) :
    w = θ * (θ - 1) ^ 4 ∨ 20 ≤ ‖w‖ := by
  have h4 : (w - (θ - 1) ^ 4) ^ 4 = ((θ - 1) * (θ - 1) ^ 4) ^ 4 := by rw [hw]; ring
  have nA : normSq (θ - 1) = 2 - 2 * θ.re := by
    rw [normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]; linear_combination hn
  have hA : (18 / 5 : ℝ) ^ 4 ≤ (2 - 2 * θ.re) ^ 4 := pow4_le (by norm_num) (by linarith)
  have hy1 : θ.im ≤ 1 := by nlinarith [sq_nonneg θ.re]
  have hy2 : -1 ≤ θ.im := by nlinarith [sq_nonneg θ.re]
  have fin : ∀ F : ℂ, w = F * (θ - 1) ^ 4 → 13 / 5 ≤ normSq F → 20 ≤ ‖w‖ := by
    intro F hF hFn
    have hnw : normSq w = normSq F * (2 - 2 * θ.re) ^ 4 := by rw [hF, map_mul, map_pow, nA]
    have h400 : 400 ≤ normSq w := by
      rw [hnw]
      have := mul_le_mul hFn hA (by positivity) (by linarith)
      first | linarith | (norm_num at this ⊢; linarith)
    have hsq := sqn w
    nlinarith [norm_nonneg w]
  rcases fourth_root h4 with h | h | h | h
  · left; linear_combination h
  · right
    apply fin (1 - (θ - 1)) (by linear_combination h)
    rw [normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]; nlinarith
  · right
    apply fin (1 + I * (θ - 1)) (by linear_combination h)
    rw [normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, sub_re, sub_im, one_re, one_im]
    nlinarith
  · right
    apply fin (1 - I * (θ - 1)) (by linear_combination h)
    rw [normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, one_re, one_im]
    nlinarith

noncomputable def orbA (θ : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then (θ - 1) ^ 4 else θ * (θ - 1) ^ 4

lemma orbA_zero (θ : ℂ) : orbA θ 0 = 0 := by rw [orbA, if_pos rfl]

lemma orbA_one (θ : ℂ) : orbA θ 1 = (θ - 1) ^ 4 := by
  rw [orbA, if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]

lemma orbA_add_two (θ : ℂ) (n : ℕ) : orbA θ (n + 2) = θ * (θ - 1) ^ 4 := by
  have h1 : n + 2 ≠ 0 := by omega
  have h2 : n + 2 ≠ 1 := by omega
  rw [orbA, if_neg h1, if_neg h2]

lemma partA (θ : ℂ) (h5 : θ ^ 5 = 1) (hx1 : θ.re ≤ -4 / 5) (hx2 : -33 / 40 ≤ θ.re)
    (hn : θ.re ^ 2 + θ.im ^ 2 = 1) : IsMisiurewicz 5 4 ((θ - 1) ^ 4) := by
  have hθ1 : θ - 1 ≠ 0 := by
    intro h
    have h' : θ = 1 := by linear_combination h
    rw [h', one_re] at hx1; norm_num at hx1
  have hθ0 : θ ≠ 0 := by
    intro h; rw [h, zero_re] at hx1; norm_num at hx1
  have ha0 : (θ - 1) ^ 4 ≠ 0 := pow_ne_zero 4 hθ1
  have hca : ‖(θ - 1) ^ 4‖ ≤ 27 / 2 := by
    have nA : normSq (θ - 1) = 2 - 2 * θ.re := by
      rw [normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]; linear_combination hn
    have hsq : ‖(θ - 1) ^ 4‖ ^ 2 = (2 - 2 * θ.re) ^ 4 := by rw [sqn, map_pow, nA]
    have hb : (2 - 2 * θ.re) ^ 4 ≤ (73 / 20) ^ 4 := pow4_le (by linarith) (by linarith)
    nlinarith [norm_nonneg ((θ - 1) ^ 4)]
  have hθa : (θ * (θ - 1) ^ 4) ^ 5 = ((θ - 1) ^ 4) ^ 5 := by rw [mul_pow, h5, one_mul]
  have hfix : (θ * (θ - 1) ^ 4 - (θ - 1) ^ 4) ^ 4 = ((θ - 1) ^ 4) ^ 5 := by ring
  have hcrit : IsCriticalOrbit 5 4 ((θ - 1) ^ 4) (orbA θ) := by
    refine ⟨orbA_zero θ, fun n => ?_⟩
    rcases n with _ | _ | n
    · show ((orbA θ 1) - (θ - 1) ^ 4) ^ 4 = (orbA θ 0) ^ 5
      rw [orbA_one, orbA_zero]; simp
    · show ((orbA θ (0 + 2)) - (θ - 1) ^ 4) ^ 4 = (orbA θ 1) ^ 5
      rw [orbA_add_two, orbA_one]; exact hfix
    · show ((orbA θ ((n + 1) + 2)) - (θ - 1) ^ 4) ^ 4 = (orbA θ (n + 2)) ^ 5
      rw [orbA_add_two, orbA_add_two, hθa]; exact hfix
  have hbdd : OrbitBounded (orbA θ) := by
    refine ⟨‖(θ - 1) ^ 4‖ + ‖θ * (θ - 1) ^ 4‖, fun n => ?_⟩
    have p1 := norm_nonneg ((θ - 1) ^ 4)
    have p2 := norm_nonneg (θ * (θ - 1) ^ 4)
    rcases n with _ | _ | n
    · rw [orbA_zero, norm_zero]; linarith
    · show ‖orbA θ 1‖ ≤ _
      rw [orbA_one]; linarith
    · show ‖orbA θ (n + 2)‖ ≤ _
      rw [orbA_add_two]; linarith
  have huniq : ∀ u, IsCriticalOrbit 5 4 ((θ - 1) ^ 4) u → OrbitBounded u → u = orbA θ := by
    intro u hu hb
    have himg : ∀ n, (u (n + 1) - (θ - 1) ^ 4) ^ 4 = ((θ - 1) ^ 4) ^ 5 →
        u (n + 1) = θ * (θ - 1) ^ 4 := by
      intro n h
      rcases branchA θ hx1 hn (u (n + 1)) h with h' | h'
      · exact h'
      · exact absurd hb (orbit_unbounded hca hu h')
    have h1 : u 1 = (θ - 1) ^ 4 := by
      have h0 : (u 1 - (θ - 1) ^ 4) ^ 4 = (u 0) ^ 5 := hu.2 0
      rw [hu.1] at h0
      have h0' : (u 1 - (θ - 1) ^ 4) ^ 4 = 0 := by rw [h0]; ring
      exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h0')
    have h2 : ∀ n, u (n + 2) = θ * (θ - 1) ^ 4 := by
      intro n
      induction n with
      | zero =>
        apply himg 1
        have h' : (u (1 + 1) - (θ - 1) ^ 4) ^ 4 = (u 1) ^ 5 := hu.2 1
        rw [h1] at h'
        exact h'
      | succ k ih =>
        apply himg (k + 2)
        have h' : (u (k + 2 + 1) - (θ - 1) ^ 4) ^ 4 = (u (k + 2)) ^ 5 := hu.2 (k + 2)
        rw [ih, hθa] at h'
        exact h'
    funext n
    rcases n with _ | _ | n
    · rw [orbA_zero, hu.1]
    · show u 1 = orbA θ 1
      rw [orbA_one, h1]
    · show u (n + 2) = orbA θ (n + 2)
      rw [orbA_add_two, h2]
  refine ⟨⟨orbA θ, ⟨hcrit, hbdd⟩, fun u hu => huniq u hu.1 hu.2⟩, fun u hu hb => ?_⟩
  rw [huniq u hu hb]
  refine ⟨⟨2, 1, by norm_num, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    show orbA θ ((m + 1) + 2) = orbA θ (m + 2)
    rw [orbA_add_two, orbA_add_two]
  · rintro ⟨n, hn, hper⟩
    rcases n with _ | _ | n
    · omega
    · have h : orbA θ 1 = orbA θ 0 := hper 0
      rw [orbA_one, orbA_zero] at h; exact ha0 h
    · have h : orbA θ (n + 2) = orbA θ 0 := hper 0
      rw [orbA_add_two, orbA_zero] at h; exact mul_ne_zero hθ0 ha0 h

lemma key_ineq (A2 r x y : ℝ) (hA1 : 449 / 125 ≤ A2) (hA2 : A2 ≤ 93 / 25) (hr0 : 0 ≤ r)
    (hr : r ≤ 4) (hlag : x ^ 2 + y ^ 2 = A2 * r ^ 2) (h1 : y ≤ x) (h2 : -y ≤ x) :
    A2 + r ^ 2 - 2 * x ≤ 9 := by
  have hx0 : 0 ≤ x := by linarith
  have hxy : y ^ 2 ≤ x ^ 2 := by nlinarith
  have hx2 : (67 / 50 * r) ^ 2 ≤ x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hA1 (sq_nonneg r)]
  have hx : 67 / 50 * r ≤ x := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (by linarith : (0 : ℝ) ≤ r + 33 / 25)]

lemma trap (b : ℂ) (hA1 : 449 / 125 ≤ normSq b) (hA2 : normSq b ≤ 93 / 25) (z : ℂ)
    (hz : ‖z‖ ≤ 3) : ∃ w, IsImage 5 4 b z w ∧ ‖w‖ ≤ 3 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 5) (by norm_num : 0 < 4)
  have hnt : ‖t‖ ^ 4 = ‖z‖ ^ 5 := by rw [← norm_pow, ← norm_pow, ht]
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hz5 : ‖z‖ ^ 5 ≤ 3 ^ 5 := by
    have h2 : ‖z‖ ^ 2 ≤ 9 := by nlinarith
    have h4 : ‖z‖ ^ 4 ≤ 81 := by nlinarith [sq_nonneg ‖z‖]
    nlinarith [pow_nonneg hz0 4]
  have hr0 : 0 ≤ ‖t‖ := norm_nonneg t
  have hr : ‖t‖ ≤ 4 := by
    by_contra h
    push_neg at h
    have : (4 : ℝ) ^ 4 ≤ ‖t‖ ^ 4 := pow4_le (by norm_num) h.le
    nlinarith
  have hsq : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by rw [sqn, normSq_apply]; ring
  have hb : normSq b = b.re ^ 2 + b.im ^ 2 := by rw [normSq_apply]; ring
  obtain ⟨x1, hx1⟩ : ∃ x, x = b.re * t.re + b.im * t.im := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, x = b.re * t.im - b.im * t.re := ⟨_, rfl⟩
  have hlag : x1 ^ 2 + x2 ^ 2 = normSq b * ‖t‖ ^ 2 := by rw [hb, hsq, hx1, hx2]; ring
  rcases le_total |x2| |x1| with h | h
  · rcases le_total 0 x1 with hs | hs
    · refine ⟨b - t, ?_, norm_le_three ?_⟩
      · show (b - t - b) ^ 4 = z ^ 5
        rw [← ht]; ring
      · have e : normSq (b - t) = normSq b + ‖t‖ ^ 2 - 2 * x1 := by
          rw [hb, hsq, hx1, normSq_apply]; simp only [sub_re, sub_im]; ring
        rw [e]
        rw [abs_of_nonneg hs] at h
        exact key_ineq _ _ x1 x2 hA1 hA2 hr0 hr hlag (abs_le.1 h).2
          (by linarith [(abs_le.1 h).1])
    · refine ⟨b + t, ?_, norm_le_three ?_⟩
      · show (b + t - b) ^ 4 = z ^ 5
        rw [← ht]; ring
      · have e : normSq (b + t) = normSq b + ‖t‖ ^ 2 - 2 * (-x1) := by
          rw [hb, hsq, hx1, normSq_apply]; simp only [add_re, add_im]; ring
        rw [e]
        rw [abs_of_nonpos hs] at h
        exact key_ineq _ _ (-x1) x2 hA1 hA2 hr0 hr (by rw [← hlag]; ring) (abs_le.1 h).2
          (by linarith [(abs_le.1 h).1])
  · rcases le_total 0 x2 with hs | hs
    · refine ⟨b + I * t, ?_, norm_le_three ?_⟩
      · show (b + I * t - b) ^ 4 = z ^ 5
        rw [← ht, show b + I * t - b = I * t by ring, I_mul_pow_four]
      · have e : normSq (b + I * t) = normSq b + ‖t‖ ^ 2 - 2 * x2 := by
          rw [hb, hsq, hx2, normSq_apply]
          simp only [add_re, add_im, mul_re, mul_im, I_re, I_im]; ring
        rw [e]
        rw [abs_of_nonneg hs] at h
        exact key_ineq _ _ x2 x1 hA1 hA2 hr0 hr (by rw [← hlag]; ring) (abs_le.1 h).2
          (by linarith [(abs_le.1 h).1])
    · refine ⟨b - I * t, ?_, norm_le_three ?_⟩
      · show (b - I * t - b) ^ 4 = z ^ 5
        rw [← ht, show (b - I * t - b) ^ 4 = (I * t) ^ 4 by ring, I_mul_pow_four]
      · have e : normSq (b - I * t) = normSq b + ‖t‖ ^ 2 - 2 * (-x2) := by
          rw [hb, hsq, hx2, normSq_apply]
          simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im]; ring
        rw [e]
        rw [abs_of_nonpos hs] at h
        exact key_ineq _ _ (-x2) x1 hA1 hA2 hr0 hr (by rw [← hlag]; ring) (abs_le.1 h).2
          (by linarith [(abs_le.1 h).1])

noncomputable def orb1 (ω b : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then b else ω * b

noncomputable def orb2 (b e : ℂ) (step : ℂ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then b else step^[n - 2] e

lemma partB (ω : ℂ) (h5 : ω ^ 5 = 1) (hc1 : 123 / 400 ≤ ω.re) (hc2 : ω.re ≤ 31 / 100)
    (hs : 0 ≤ ω.im) (hn : ω.re ^ 2 + ω.im ^ 2 = 1) : ¬ IsMisiurewicz 5 4 ((ω - 1) ^ 4) := by
  have nA : normSq (ω - 1) = 2 - 2 * ω.re := by
    rw [normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]; linear_combination hn
  obtain ⟨b, hbdef⟩ : ∃ b, b = (ω - 1) ^ 4 := ⟨_, rfl⟩
  rw [← hbdef]
  have hbn : normSq b = (2 - 2 * ω.re) ^ 4 := by rw [hbdef, map_pow, nA]
  have hA1 : 449 / 125 ≤ normSq b := by
    rw [hbn]
    have : (69 / 50 : ℝ) ^ 4 ≤ (2 - 2 * ω.re) ^ 4 := pow4_le (by norm_num) (by linarith)
    first | linarith | (norm_num at this ⊢; linarith)
  have hA2 : normSq b ≤ 93 / 25 := by
    rw [hbn]
    have : (2 - 2 * ω.re) ^ 4 ≤ (277 / 200 : ℝ) ^ 4 := pow4_le (by linarith) (by linarith)
    first | linarith | (norm_num at this ⊢; linarith)
  have hω1 : ω - 1 ≠ 0 := by
    intro h
    have h' : ω = 1 := by linear_combination h
    rw [h', one_re] at hc2; norm_num at hc2
  have hb0 : b ≠ 0 := by rw [hbdef]; exact pow_ne_zero 4 hω1
  have hkey : ((ω - 1) * b) ^ 4 = b ^ 5 := by rw [hbdef]; ring
  have hωb : (ω * b) ^ 5 = b ^ 5 := by rw [mul_pow, h5, one_mul]
  have hωb' : (ω * b - b) ^ 4 = b ^ 5 := by rw [show ω * b - b = (ω - 1) * b by ring, hkey]
  obtain ⟨e, hedef⟩ : ∃ e, e = b + I * ((ω - 1) * b) := ⟨_, rfl⟩
  have he_img : (e - b) ^ 4 = b ^ 5 := by
    rw [hedef, show b + I * ((ω - 1) * b) - b = I * ((ω - 1) * b) by ring, I_mul_pow_four, hkey]
  have he_norm : ‖e‖ ≤ 3 := by
    have e1 : e = (1 + I * (ω - 1)) * b := by rw [hedef]; ring
    have e2 : normSq (1 + I * (ω - 1)) = 3 - 2 * ω.im - 2 * ω.re := by
      rw [normSq_apply]
      simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, sub_re, sub_im, one_re, one_im]
      linear_combination hn
    apply norm_le_three
    rw [e1, map_mul, e2]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 477 / 200 - (3 - 2 * ω.im - 2 * ω.re))
      (normSq_nonneg b)]
  have he_ne : e ≠ ω * b := by
    intro h
    have h' : (I - 1) * ((ω - 1) * b) = 0 := by rw [hedef] at h; linear_combination h
    have hI1 : I - 1 ≠ 0 := by
      intro h''
      have := congrArg Complex.re h''
      simp at this
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact hI1 h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact hω1 h2
      · exact hb0 h2
  choose! step hstep using trap b hA1 hA2
  have hiter : ∀ n, ‖step^[n] e‖ ≤ 3 := by
    intro n
    induction n with
    | zero => exact he_norm
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep _ ih).2
  -- orbit 1
  have o1_0 : orb1 ω b 0 = 0 := by rw [orb1, if_pos rfl]
  have o1_1 : orb1 ω b 1 = b := by rw [orb1, if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
  have o1_n : ∀ n, orb1 ω b (n + 2) = ω * b := by
    intro n
    rw [orb1, if_neg (by omega : n + 2 ≠ 0), if_neg (by omega : n + 2 ≠ 1)]
  have o2_0 : orb2 b e step 0 = 0 := by rw [orb2, if_pos rfl]
  have o2_1 : orb2 b e step 1 = b := by
    rw [orb2, if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
  have o2_n : ∀ n, orb2 b e step (n + 2) = step^[n] e := by
    intro n
    rw [orb2, if_neg (by omega : n + 2 ≠ 0), if_neg (by omega : n + 2 ≠ 1), Nat.add_sub_cancel]
  have c1 : IsCriticalOrbit 5 4 b (orb1 ω b) := by
    refine ⟨o1_0, fun n => ?_⟩
    rcases n with _ | _ | n
    · show (orb1 ω b 1 - b) ^ 4 = (orb1 ω b 0) ^ 5
      rw [o1_1, o1_0]; simp
    · show (orb1 ω b (0 + 2) - b) ^ 4 = (orb1 ω b 1) ^ 5
      rw [o1_n, o1_1]; exact hωb'
    · show (orb1 ω b ((n + 1) + 2) - b) ^ 4 = (orb1 ω b (n + 2)) ^ 5
      rw [o1_n, o1_n, hωb]; exact hωb'
  have b1 : OrbitBounded (orb1 ω b) := by
    refine ⟨‖b‖ + ‖ω * b‖, fun n => ?_⟩
    have p1 := norm_nonneg b
    have p2 := norm_nonneg (ω * b)
    rcases n with _ | _ | n
    · rw [o1_0, norm_zero]; linarith
    · show ‖orb1 ω b 1‖ ≤ _
      rw [o1_1]; linarith
    · show ‖orb1 ω b (n + 2)‖ ≤ _
      rw [o1_n]; linarith
  have c2 : IsCriticalOrbit 5 4 b (orb2 b e step) := by
    refine ⟨o2_0, fun n => ?_⟩
    rcases n with _ | _ | n
    · show (orb2 b e step 1 - b) ^ 4 = (orb2 b e step 0) ^ 5
      rw [o2_1, o2_0]; simp
    · show (orb2 b e step (0 + 2) - b) ^ 4 = (orb2 b e step 1) ^ 5
      rw [o2_n, o2_1]; exact he_img
    · show (orb2 b e step ((n + 1) + 2) - b) ^ 4 = (orb2 b e step (n + 2)) ^ 5
      rw [o2_n, o2_n, Function.iterate_succ_apply']
      exact (hstep _ (hiter n)).1
  have b2 : OrbitBounded (orb2 b e step) := by
    refine ⟨‖b‖ + 3, fun n => ?_⟩
    have p1 := norm_nonneg b
    rcases n with _ | _ | n
    · rw [o2_0, norm_zero]; linarith
    · show ‖orb2 b e step 1‖ ≤ _
      rw [o2_1]; linarith
    · show ‖orb2 b e step (n + 2)‖ ≤ _
      rw [o2_n]; linarith [hiter n]
  rintro ⟨⟨u, -, huniq⟩, -⟩
  have e1 := huniq (orb1 ω b) ⟨c1, b1⟩
  have e2 := huniq (orb2 b e step) ⟨c2, b2⟩
  have h := congrFun (e1.trans e2.symm) (0 + 2)
  rw [o1_n, o2_n] at h
  exact he_ne h.symm

/-- Main theorem (explicit form): the tip `(ζ^3 - 1)^4` of `M_{5,4}` is a Misiurewicz point, its Galois conjugate
`(ζ - 1)^4` (a root of its minimal polynomial over ℚ) is not. -/
theorem explicit_counterexample :
    IsIntegral ℚ ((ζ ^ 3 - 1) ^ 4) ∧
    aeval ((ζ - 1) ^ 4) (minpoly ℚ ((ζ ^ 3 - 1) ^ 4)) = 0 ∧
    IsMisiurewicz 5 4 ((ζ ^ 3 - 1) ^ 4) ∧
    ¬ IsMisiurewicz 5 4 ((ζ - 1) ^ 4) := by
  refine ⟨a_integral, galois, ?_, ?_⟩
  · refine partA (ζ ^ 3) theta_pow5 ?_ ?_ theta_norm
    · rw [theta_re]; linarith [sqrt5_lo, sqrt5_hi]
    · rw [theta_re]; linarith [sqrt5_lo, sqrt5_hi]
  · refine partB ζ zeta_pow5 ?_ ?_ zeta_im_pos.le zeta_norm
    · rw [zeta_re_val]; linarith [sqrt5_lo, sqrt5_hi]
    · rw [zeta_re_val]; linarith [sqrt5_lo, sqrt5_hi]

/-- Answer to Question 1.1 (first sentence): not every Galois conjugate of a Misiurewicz point is one. -/
theorem question_1_1_negative :
    ¬ ∀ p q : ℕ, q < p → 1 ≤ q → ∀ a a' : ℂ, IsMisiurewicz p q a →
      IsIntegral ℚ a → aeval a' (minpoly ℚ a) = 0 → IsMisiurewicz p q a' := by
  intro h
  obtain ⟨hint, hroot, hA, hB⟩ := explicit_counterexample
  exact hB (h 5 4 (by norm_num) (by norm_num) _ _ hA hint hroot)

end Misiurewicz

#print axioms Misiurewicz.explicit_counterexample
#print axioms Misiurewicz.question_1_1_negative
