/-
Pending (December 19, 2026): Question 1.1 of Morales and Siqueira, arXiv:2612.19584v1 (is every Galois conjugate of a Misiurewicz point a Misiurewicz point?), answered no at (p, q) = (5, 4) and for every odd p ≥ 7 with q = p − 1. Compiled on lean-sandbox.yml (runs 50543827750, 50548524007, standard axioms; planted defects fail). NOT YET a result: independent review and novelty pass under way. By Claude Opus 5.5.
-/
import Mathlib

/-! Definitions copied verbatim from Misiurewicz54.lean (frozen Statement.lean block). -/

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

/-! ## Uniform family (Claude Opus 5.5, December 19, 2026): odd p ≥ 7, q = p − 1 -/

lemma sqn (w : ℂ) : ‖w‖ ^ 2 = normSq w := by
  first
  | exact Complex.sq_norm w
  | exact (Complex.normSq_eq_norm_sq w).symm

lemma normSq_add' (b v : ℂ) :
    normSq (b + v) = normSq b + normSq v + 2 * ((starRingEnd ℂ) b * v).re := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]; ring

lemma norm_le_one_of_normSq {w : ℂ} (h : normSq w ≤ 1) : ‖w‖ ≤ 1 := by
  have := sqn w
  nlinarith [norm_nonneg w]

/-- cos x ≤ −1/2 on [2π/3, 4π/3]. -/
lemma cos_le_neg_half {x : ℝ} (h1 : 2 * Real.pi / 3 ≤ x) (h2 : x ≤ 4 * Real.pi / 3) :
    Real.cos x ≤ -1 / 2 := by
  have hpi := Real.pi_pos
  have hc : Real.cos (x - Real.pi) = - Real.cos x := Real.cos_sub_pi x
  have habs : |x - Real.pi| ≤ Real.pi / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have hcos : Real.cos (Real.pi / 3) ≤ Real.cos |x - Real.pi| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
  rw [Real.cos_abs, Real.cos_pi_div_three] at hcos
  linarith

/-- Rotation step: some q-th root of unity ρ turns y into the half-plane Re ≤ −‖y‖/2 (q ≥ 3). -/
lemma rot (q : ℕ) (hq : 3 ≤ q) (y : ℂ) :
    ∃ ρ : ℂ, ρ ^ q = 1 ∧ ‖ρ‖ = 1 ∧ (ρ * y).re ≤ -(‖y‖ / 2) := by
  have hpi := Real.pi_pos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = Complex.arg y := ⟨_, rfl⟩
  have hy : y = (‖y‖ : ℂ) * Complex.exp (φ * I) := by
    rw [hφ]
    first
    | exact (Complex.norm_mul_exp_arg_mul_I y).symm
    | exact (Complex.abs_mul_exp_arg_mul_I y).symm
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈(2 * Real.pi / 3 - φ) * q / (2 * Real.pi)⌉ := ⟨_, rfl⟩
  have hc1 : (2 * Real.pi / 3 - φ) * q / (2 * Real.pi) ≤ m := by rw [hm]; exact Int.le_ceil _
  have hc2 : (m : ℝ) < (2 * Real.pi / 3 - φ) * q / (2 * Real.pi) + 1 := by
    rw [hm]; exact Int.ceil_lt_add_one _
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc1' : (2 * Real.pi / 3 - φ) * q ≤ m * (2 * Real.pi) := by
    have := mul_le_mul_of_nonneg_right hc1 h2pi.le
    rwa [div_mul_cancel₀ _ h2pi.ne'] at this
  have hc2' : (m : ℝ) * (2 * Real.pi) < (2 * Real.pi / 3 - φ) * q + 2 * Real.pi := by
    have := mul_lt_mul_of_pos_right hc2 h2pi
    rwa [add_mul, div_mul_cancel₀ _ h2pi.ne', one_mul] at this
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * Real.pi * m / q := ⟨_, rfl⟩
  have hθq : θ * q = 2 * Real.pi * m := by rw [hθ]; field_simp
  refine ⟨Complex.exp (θ * I), ?_, ?_, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have hθc : (θ : ℂ) * q = 2 * Real.pi * m := by exact_mod_cast hθq
    have hx : (q : ℂ) * ((θ : ℂ) * I) = (m : ℂ) * (2 * Real.pi * I) := by
      linear_combination I * hθc
    rw [hx, Complex.exp_int_mul_two_pi_mul_I]
  · exact Complex.norm_exp_ofReal_mul_I θ
  · have e : Complex.exp (θ * I) * y = (‖y‖ : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * I) := by
      calc Complex.exp (θ * I) * y
          = Complex.exp (θ * I) * ((‖y‖ : ℂ) * Complex.exp (φ * I)) := by rw [← hy]
        _ = (‖y‖ : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * I) := by
            rw [show (((θ + φ : ℝ) : ℂ) * I) = (θ : ℂ) * I + (φ : ℂ) * I by push_cast; ring,
              Complex.exp_add]
            ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hθ1 : 2 * Real.pi / 3 - φ ≤ θ := by
      by_contra h
      push_neg at h
      have := mul_lt_mul_of_pos_right h hqpos
      linarith
    have hθ2 : θ ≤ 2 * Real.pi / 3 - φ + 2 * Real.pi / 3 := by
      by_contra h
      push_neg at h
      have := mul_lt_mul_of_pos_right h hqpos
      have h3 : 3 * Real.pi ≤ q * Real.pi := mul_le_mul_of_nonneg_right hq3 hpi.le
      linarith
    have hcos := cos_le_neg_half (x := θ + φ) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hcos (norm_nonneg y)
    linarith

/-- Lemma T with r = 1: if ‖b‖ ≤ 1 and q ≥ 3, every point of the closed unit disk has an image in it. -/
lemma trap (p q : ℕ) (hq : 3 ≤ q) (b : ℂ) (hb : ‖b‖ ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ w, IsImage p q b z w ∧ ‖w‖ ≤ 1 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ p) (show 0 < q by omega)
  have hnu : ‖u‖ ^ q = ‖z‖ ^ p := by rw [← norm_pow, ← norm_pow, hu]
  have ht : ‖u‖ ≤ 1 := by
    by_contra h
    push_neg at h
    have h1 : 1 < ‖u‖ ^ q := by
      first
      | exact one_lt_pow₀ h (by omega)
      | exact one_lt_pow h (by omega)
    have h2 : ‖z‖ ^ p ≤ 1 := by
      first
      | exact pow_le_one₀ (norm_nonneg z) hz
      | exact pow_le_one _ (norm_nonneg z) hz
    linarith
  obtain ⟨ρ, hρq, hρn, hρre⟩ := rot q hq ((starRingEnd ℂ) b * u)
  refine ⟨b + ρ * u, ?_, ?_⟩
  · show (b + ρ * u - b) ^ q = z ^ p
    rw [show b + ρ * u - b = ρ * u by ring, mul_pow, hρq, one_mul, hu]
  · have hy : ‖(starRingEnd ℂ) b * u‖ = ‖b‖ * ‖u‖ := by
      rw [norm_mul]
      first
      | rw [Complex.norm_conj]
      | simp
    have hre : ((starRingEnd ℂ) b * (ρ * u)).re ≤ -(‖b‖ * ‖u‖ / 2) := by
      rw [show (starRingEnd ℂ) b * (ρ * u) = ρ * ((starRingEnd ℂ) b * u) by ring, ← hy]
      exact hρre
    have hn : normSq (b + ρ * u) = ‖b‖ ^ 2 + ‖u‖ ^ 2 + 2 * ((starRingEnd ℂ) b * (ρ * u)).re := by
      rw [normSq_add', ← sqn b, ← sqn (ρ * u), norm_mul, hρn, one_mul]
    apply norm_le_one_of_normSq
    rw [hn]
    have hb0 := norm_nonneg b
    have hu0 := norm_nonneg u
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 ht), mul_nonneg hb0 (sub_nonneg.2 hb),
      mul_nonneg hu0 (sub_nonneg.2 ht)]

noncomputable def orb1 (ω b : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then b else ω * b

noncomputable def orb2 (b e : ℂ) (step : ℂ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n = 1 then b else step^[n - 2] e

/-- Theorem 1 for c = (ζ − 1)^q, p = q + 1, q even: two bounded critical orbits
0, c, ζc, ζc, … and 0, c, (2 − ζ)c, … (the exit is the rotation by −1, available since q is even). -/
lemma partB (p q : ℕ) (hpq : p = q + 1) (hq6 : 6 ≤ q) (hqe : Even q) (ζ : ℂ) (h5 : ζ ^ p = 1)
    (hζ1 : ζ ≠ 1) (hc : 119 / 200 ≤ ζ.re) (hn : ζ.re ^ 2 + ζ.im ^ 2 = 1) :
    ¬ IsMisiurewicz p q ((ζ - 1) ^ q) := by
  subst hpq
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 - 2 * ζ.re := ⟨_, rfl⟩
  have nA : normSq (ζ - 1) = d := by
    rw [hd, normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]; linear_combination hn
  have hd0 : 0 ≤ d := by rw [← nA]; exact normSq_nonneg _
  have hd1 : d ≤ 81 / 100 := by rw [hd]; linarith
  obtain ⟨b, hbdef⟩ : ∃ b, b = (ζ - 1) ^ q := ⟨_, rfl⟩
  rw [← hbdef]
  have hbn : normSq b = d ^ q := by rw [hbdef, map_pow, nA]
  have hdq : d ^ q ≤ d ^ 6 := by
    first
    | exact pow_le_pow_of_le_one hd0 (by linarith) hq6
    | exact pow_le_pow_right_of_le_one₀ hd0 (by linarith) hq6
  have hd6 : d ^ 6 ≤ (81 / 100) ^ 6 := by
    first
    | exact pow_le_pow_left₀ hd0 hd1 6
    | exact pow_le_pow_left hd0 hd1 6
  have hb1 : ‖b‖ ≤ 1 := by
    apply norm_le_one_of_normSq
    rw [hbn]
    have : ((81 : ℝ) / 100) ^ 6 ≤ 1 := by norm_num
    linarith
  have hω1 : ζ - 1 ≠ 0 := sub_ne_zero.2 hζ1
  have hb0 : b ≠ 0 := by rw [hbdef]; exact pow_ne_zero q hω1
  have hkey : ((ζ - 1) * b) ^ q = b ^ (q + 1) := by rw [mul_pow, ← hbdef]; ring
  have hωb : (ζ * b) ^ (q + 1) = b ^ (q + 1) := by rw [mul_pow, h5, one_mul]
  have hωb' : (ζ * b - b) ^ q = b ^ (q + 1) := by rw [show ζ * b - b = (ζ - 1) * b by ring, hkey]
  obtain ⟨e, hedef⟩ : ∃ e, e = b - (ζ - 1) * b := ⟨_, rfl⟩
  have he_img : (e - b) ^ q = b ^ (q + 1) := by
    rw [hedef, show b - (ζ - 1) * b - b = -((ζ - 1) * b) by ring, hqe.neg_pow, hkey]
  have he_norm : ‖e‖ ≤ 1 := by
    have e1 : e = (1 - (ζ - 1)) * b := by rw [hedef]; ring
    have e2 : normSq (1 - (ζ - 1)) = 1 + 2 * d := by
      rw [hd, normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]; linear_combination hn
    apply norm_le_one_of_normSq
    rw [e1, map_mul, e2, hbn]
    have h1 : (1 + 2 * d) * d ^ q ≤ (1 + 2 * (81 / 100)) * (81 / 100) ^ 6 :=
      mul_le_mul (by linarith) (hdq.trans hd6) (pow_nonneg hd0 q) (by norm_num)
    have h2 : (1 + 2 * (81 / 100 : ℝ)) * (81 / 100) ^ 6 ≤ 1 := by norm_num
    linarith
  have he_ne : e ≠ ζ * b := by
    intro h
    have h' : (2 : ℂ) * ((ζ - 1) * b) = 0 := by
      rw [hedef] at h; linear_combination (-1 : ℂ) * h
    rcases mul_eq_zero.1 h' with h1 | h1
    · norm_num at h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact hω1 h2
      · exact hb0 h2
  choose! step hstep using trap (q + 1) q (by omega) b hb1
  have hiter : ∀ n, ‖step^[n] e‖ ≤ 1 := by
    intro n
    induction n with
    | zero => exact he_norm
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep _ ih).2
  have hz0 : (b - b) ^ q = (0 : ℂ) ^ (q + 1) := by
    rw [sub_self, zero_pow (by omega : q ≠ 0), zero_pow (by omega : q + 1 ≠ 0)]
  have o1_0 : orb1 ζ b 0 = 0 := by rw [orb1, if_pos rfl]
  have o1_1 : orb1 ζ b 1 = b := by rw [orb1, if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
  have o1_n : ∀ n, orb1 ζ b (n + 2) = ζ * b := by
    intro n
    rw [orb1, if_neg (by omega : n + 2 ≠ 0), if_neg (by omega : n + 2 ≠ 1)]
  have o2_0 : orb2 b e step 0 = 0 := by rw [orb2, if_pos rfl]
  have o2_1 : orb2 b e step 1 = b := by
    rw [orb2, if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
  have o2_n : ∀ n, orb2 b e step (n + 2) = step^[n] e := by
    intro n
    rw [orb2, if_neg (by omega : n + 2 ≠ 0), if_neg (by omega : n + 2 ≠ 1), Nat.add_sub_cancel]
  have c1 : IsCriticalOrbit (q + 1) q b (orb1 ζ b) := by
    refine ⟨o1_0, fun n => ?_⟩
    rcases n with _ | _ | n
    · show (orb1 ζ b 1 - b) ^ q = (orb1 ζ b 0) ^ (q + 1)
      rw [o1_1, o1_0]; exact hz0
    · show (orb1 ζ b (0 + 2) - b) ^ q = (orb1 ζ b 1) ^ (q + 1)
      rw [o1_n, o1_1]; exact hωb'
    · show (orb1 ζ b ((n + 1) + 2) - b) ^ q = (orb1 ζ b (n + 2)) ^ (q + 1)
      rw [o1_n, o1_n, hωb]; exact hωb'
  have b1 : OrbitBounded (orb1 ζ b) := by
    refine ⟨‖b‖ + ‖ζ * b‖, fun n => ?_⟩
    have p1 := norm_nonneg b
    have p2 := norm_nonneg (ζ * b)
    rcases n with _ | _ | n
    · rw [o1_0, norm_zero]; linarith
    · show ‖orb1 ζ b 1‖ ≤ _
      rw [o1_1]; linarith
    · show ‖orb1 ζ b (n + 2)‖ ≤ _
      rw [o1_n]; linarith
  have c2 : IsCriticalOrbit (q + 1) q b (orb2 b e step) := by
    refine ⟨o2_0, fun n => ?_⟩
    rcases n with _ | _ | n
    · show (orb2 b e step 1 - b) ^ q = (orb2 b e step 0) ^ (q + 1)
      rw [o2_1, o2_0]; exact hz0
    · show (orb2 b e step (0 + 2) - b) ^ q = (orb2 b e step 1) ^ (q + 1)
      rw [o2_n, o2_1]; exact he_img
    · show (orb2 b e step ((n + 1) + 2) - b) ^ q = (orb2 b e step (n + 2)) ^ (q + 1)
      rw [o2_n, o2_n, Function.iterate_succ_apply']
      exact (hstep _ (hiter n)).1
  have b2 : OrbitBounded (orb2 b e step) := by
    refine ⟨‖b‖ + 1, fun n => ?_⟩
    have p1 := norm_nonneg b
    rcases n with _ | _ | n
    · rw [o2_0, norm_zero]; linarith
    · show ‖orb2 b e step 1‖ ≤ _
      rw [o2_1]; linarith
    · show ‖orb2 b e step (n + 2)‖ ≤ _
      rw [o2_n]; linarith [hiter n]
  rintro ⟨⟨u, -, huniq⟩, -⟩
  have e1 := huniq (orb1 ζ b) ⟨c1, b1⟩
  have e2 := huniq (orb2 b e step) ⟨c2, b2⟩
  have h := congrFun (e1.trans e2.symm) (0 + 2)
  rw [o1_n, o2_n] at h
  exact he_ne h.symm

/-! ### The root of unity ζ_p = exp(2πi/p) -/

/-- ζ_p, written exactly as in the main statement. -/
noncomputable def zp (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

lemma zp_prim (p : ℕ) (hp : 0 < p) : IsPrimitiveRoot (zp p) p := by
  have h := Complex.isPrimitiveRoot_exp p (by omega)
  first
  | exact h
  | (unfold zp; exact h)
  | (simpa [zp] using h)

lemma zp_eq (p : ℕ) : zp p = Complex.exp (((2 * Real.pi / p : ℝ) : ℂ) * I) := by
  unfold zp; congr 1; push_cast; ring

lemma zp_re (p : ℕ) : (zp p).re = Real.cos (2 * Real.pi / p) := by
  first
  | rw [zp_eq, Complex.exp_ofReal_mul_I_re]
  | (rw [zp_eq, Complex.exp_re]; simp)

lemma zp_im (p : ℕ) : (zp p).im = Real.sin (2 * Real.pi / p) := by
  first
  | rw [zp_eq, Complex.exp_ofReal_mul_I_im]
  | (rw [zp_eq, Complex.exp_im]; simp)

lemma zp_norm (p : ℕ) : (zp p).re ^ 2 + (zp p).im ^ 2 = 1 := by
  rw [zp_re, zp_im]; exact Real.cos_sq_add_sin_sq _

/-- 1 − x²/2 ≤ cos x on [0, π], via cos x = 1 − 2 sin²(x/2) and sin t ≤ t. -/
lemma cos_lb (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ Real.pi) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hs : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by linarith)
  have hs0 : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h2 := Real.cos_two_mul (x / 2)
  have h3 := Real.sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h2
  nlinarith [mul_le_mul hs hs hs0 (by linarith : (0 : ℝ) ≤ x / 2)]

lemma pi_lt : Real.pi < 63 / 20 := by
  first
  | (have h := Real.pi_lt_315; norm_num at h; linarith)
  | (have h := Real.pi_lt_d2; norm_num at h; linarith)
  | (have h := Real.pi_lt_3141593; norm_num at h; linarith)
  | (have h := Real.pi_lt_31416; norm_num at h; linarith)

lemma zp_re_lb (p : ℕ) (hp : 7 ≤ p) : 119 / 200 ≤ (zp p).re := by
  rw [zp_re]
  have hpR : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have hpi := Real.pi_pos
  have hpi2 := pi_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hx0 : 0 ≤ 2 * Real.pi / p := by positivity
  have hxp : 2 * Real.pi / p * p = 2 * Real.pi := by field_simp
  have h7 := mul_le_mul_of_nonneg_left hpR hx0
  have hx1 : 2 * Real.pi / p ≤ 9 / 10 := by linarith
  have hc := cos_lb (2 * Real.pi / p) hx0 (by linarith)
  nlinarith

/-! ### Integrality and Galois conjugacy -/

lemma zp_integral (p : ℕ) (hp : 0 < p) : IsIntegral ℚ (zp p) := by
  first
  | exact ((zp_prim p hp).isIntegral hp).tower_top
  | exact ⟨X ^ p - C 1, monic_X_pow_sub_C 1 (by omega), by simp [(zp_prim p hp).pow_eq_one]⟩

lemma a_integral (p : ℕ) (hp : 0 < p) :
    IsIntegral ℚ ((zp p ^ ((p + 1) / 2) - 1) ^ (p - 1)) :=
  (((zp_integral p hp).pow _).sub isIntegral_one).pow _

lemma galois (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) :
    aeval ((zp p - 1) ^ (p - 1)) (minpoly ℚ ((zp p ^ ((p + 1) / 2) - 1) ^ (p - 1))) = 0 := by
  have hpr := zp_prim p (by omega)
  have hcop : Nat.Coprime 2 p := by
    first
    | exact Nat.coprime_two_left.2 hodd
    | exact Nat.prime_two.coprime_iff_not_dvd.2 (by obtain ⟨k, hk⟩ := hodd; omega)
    | (obtain ⟨k, hk⟩ := hodd; rw [hk]; simp)
  obtain ⟨k, hk⟩ := hodd
  have hp2 : IsPrimitiveRoot (zp p ^ 2) p := hpr.pow_of_coprime 2 hcop
  have h23 : (zp p ^ 2) ^ ((p + 1) / 2) = zp p := by
    rw [← pow_mul, show 2 * ((p + 1) / 2) = p + 1 by omega, pow_succ, hpr.pow_eq_one, one_mul]
  have hg1 : aeval (zp p) (((X : ℚ[X]) ^ ((p + 1) / 2) - 1) ^ (p - 1)) =
      (zp p ^ ((p + 1) / 2) - 1) ^ (p - 1) := by
    simp only [map_pow, map_sub, aeval_X, map_one]
  have hg2 : aeval (zp p ^ 2) (((X : ℚ[X]) ^ ((p + 1) / 2) - 1) ^ (p - 1)) =
      (zp p - 1) ^ (p - 1) := by
    simp only [map_pow, map_sub, aeval_X, map_one]
    rw [h23]
  have h1 : aeval (zp p) ((minpoly ℚ ((zp p ^ ((p + 1) / 2) - 1) ^ (p - 1))).comp
      (((X : ℚ[X]) ^ ((p + 1) / 2) - 1) ^ (p - 1))) = 0 := by
    rw [aeval_comp, hg1]; exact minpoly.aeval ℚ _
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ (zp p) h1
  have hmin : minpoly ℚ (zp p ^ 2) = minpoly ℚ (zp p) := by
    first
    | rw [← cyclotomic_eq_minpoly_rat hp2 (by omega), ← cyclotomic_eq_minpoly_rat hpr (by omega)]
    | rw [← cyclotomic_eq_minpoly_rat hp2, ← cyclotomic_eq_minpoly_rat hpr]
  have h2 : aeval (zp p ^ 2) ((minpoly ℚ ((zp p ^ ((p + 1) / 2) - 1) ^ (p - 1))).comp
      (((X : ℚ[X]) ^ ((p + 1) / 2) - 1) ^ (p - 1))) = 0 := by
    rw [hr, map_mul, ← hmin, minpoly.aeval, zero_mul]
  rwa [aeval_comp, hg2] at h2

/-! ### Main theorem -/

/-- Core form, with `zp p` for ζ_p. -/
theorem uniform_core (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) :
    IsIntegral ℚ ((zp p ^ ((p + 1) / 2) - 1) ^ (p - 1)) ∧
    aeval ((zp p - 1) ^ (p - 1)) (minpoly ℚ ((zp p ^ ((p + 1) / 2) - 1) ^ (p - 1))) = 0 ∧
    ¬ IsMisiurewicz p (p - 1) ((zp p - 1) ^ (p - 1)) := by
  have hq : Even (p - 1) := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  have hpr := zp_prim p (by omega)
  exact ⟨a_integral p (by omega), galois p hp hodd,
    partB p (p - 1) (by omega) (by omega) hq (zp p) hpr.pow_eq_one (hpr.ne_one (by omega))
      (zp_re_lb p hp) (zp_norm p)⟩

/-- For every odd p ≥ 7, with ζ_p = exp(2πi/p): a = (ζ_p^((p+1)/2) − 1)^(p−1) is algebraic over ℚ,
a' = (ζ_p − 1)^(p−1) is a root of its minimal polynomial (a Galois conjugate), and a' is not a
Misiurewicz point of the correspondence (w − a')^(p−1) = z^p. -/
theorem uniform_nonMisiurewicz_conjugate (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) :
    let ζp : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    let a : ℂ := (ζp ^ ((p + 1) / 2) - 1) ^ (p - 1)
    let a' : ℂ := (ζp - 1) ^ (p - 1)
    IsIntegral ℚ a ∧ aeval a' (minpoly ℚ a) = 0 ∧ ¬ IsMisiurewicz p (p - 1) a' := by
  intro ζp a a'
  exact uniform_core p hp hodd

/-! ## Stretch: the tip a = (ϑ − 1)^(p−1), ϑ = ζ_p^((p+1)/2), is a Misiurewicz point (uniform in odd p ≥ 7) -/

/-- ϑ = ζ_p^((p+1)/2) = −exp(iπ/p) for odd p. -/
lemma theta_eq (p : ℕ) (hodd : Odd p) :
    zp p ^ ((p + 1) / 2) = -Complex.exp (((Real.pi / p : ℝ) : ℂ) * I) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk0 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  calc zp (2 * k + 1) ^ (k + 1)
      = Complex.exp (((k + 1 : ℕ) : ℂ) * (2 * Real.pi * I / ((2 * k + 1 : ℕ) : ℂ))) := by
        unfold zp; exact (Complex.exp_nat_mul _ (k + 1)).symm
    _ = Complex.exp (Real.pi * I + ((Real.pi / ((2 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) := by
        congr 1
        have hD : (2 * (k : ℂ) + 1) * (2 * (k : ℂ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hk0
        push_cast
        simp only [div_eq_mul_inv]
        linear_combination (↑Real.pi * I) * hD
    _ = -Complex.exp (((Real.pi / ((2 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) := by
        rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- Bounds on C = cos(π/(2p)) for p ≥ 7. -/
lemma C_bounds (p : ℕ) (hp : 7 ≤ p) :
    97 / 100 ≤ Real.cos (Real.pi / (2 * p)) ∧ Real.cos (Real.pi / (2 * p)) < 1 ∧
      Real.pi / (2 * p) ≤ 9 / 40 ∧ 0 < Real.pi / (2 * p) := by
  have hpi := Real.pi_pos
  have hpi2 := pi_lt
  have hpR : (7 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.pi / (2 * p) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu2 : u * (2 * p) = Real.pi := by rw [hu]; field_simp
  have h14 := mul_le_mul_of_nonneg_left hpR hu0.le
  have hu1 : u ≤ 9 / 40 := by nlinarith
  have hc := cos_lb u hu0.le (by linarith)
  have hS : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have hsc := Real.sin_sq_add_cos_sq u
  have hC : 97 / 100 ≤ Real.cos u := by nlinarith [mul_le_mul hu1 hu1 hu0.le (by norm_num : (0 : ℝ) ≤ 9 / 40)]
  refine ⟨hC, ?_, hu1, hu0⟩
  nlinarith [mul_pos hS hS]

/-- ‖ϑ − 1‖ = 2 cos(π/(2p)). -/
lemma theta_norm (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) :
    ‖zp p ^ ((p + 1) / 2) - 1‖ = 2 * Real.cos (Real.pi / (2 * p)) ∧
    (zp p ^ ((p + 1) / 2)).re = -Real.cos (Real.pi / p) ∧
    (zp p ^ ((p + 1) / 2)).im = -Real.sin (Real.pi / p) := by
  have hth := theta_eq p hodd
  have hre : (zp p ^ ((p + 1) / 2)).re = -Real.cos (Real.pi / p) := by
    rw [hth, neg_re, Complex.exp_ofReal_mul_I_re]
  have him : (zp p ^ ((p + 1) / 2)).im = -Real.sin (Real.pi / p) := by
    rw [hth, neg_im, Complex.exp_ofReal_mul_I_im]
  refine ⟨?_, hre, him⟩
  have hpu : Real.pi / p = 2 * (Real.pi / (2 * p)) := by
    first
    | ring
    | field_simp
    | (field_simp; ring)
  have h2 := Real.cos_two_mul (Real.pi / (2 * p))
  have hX := Real.sin_sq_add_cos_sq (2 * (Real.pi / (2 * p)))
  have hsq : ‖zp p ^ ((p + 1) / 2) - 1‖ ^ 2 = (2 * Real.cos (Real.pi / (2 * p))) ^ 2 := by
    rw [sqn, normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im]
    rw [hre, him, hpu]
    linear_combination hX + 2 * h2
  have h0 : 0 ≤ 2 * Real.cos (Real.pi / (2 * p)) := by
    have := (C_bounds p hp).1
    linarith
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq h0]

/-- The exits avoid the escape threshold: cos(2πi/q + π/(2p)) ≤ cos(3π/(2p)) for 1 ≤ i < q, p = q + 1. -/
lemma angle_bd (p q i : ℕ) (hpq : p = q + 1) (hq : 6 ≤ q) (hi1 : 1 ≤ i) (hiq : i < q) :
    Real.cos (2 * Real.pi * i / q + Real.pi / (2 * p)) ≤ Real.cos (3 * (Real.pi / (2 * p))) := by
  have hpi := Real.pi_pos
  have hqR : (6 : ℝ) ≤ q := by exact_mod_cast hq
  have hpR : (p : ℝ) = q + 1 := by rw [hpq]; push_cast; ring
  have hiR1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hiqR : (i : ℝ) + 1 ≤ q := by
    have : i + 1 ≤ q := hiq
    exact_mod_cast this
  have hq0 : (0 : ℝ) < q := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.pi / (2 * p) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 2 * Real.pi / q := ⟨_, rfl⟩
  have hu2 : u * (2 * p) = Real.pi := by rw [hu]; field_simp
  have hgq : g * q = 2 * Real.pi := by rw [hg]; field_simp
  have hγ : 2 * Real.pi * i / q = g * i := by rw [hg]; ring
  rw [hγ, ← hu]
  have hu0 : 0 < u := by rw [hu]; positivity
  have hg0 : 0 < g := by rw [hg]; positivity
  have hg4 : 4 * u ≤ g := by
    by_contra h
    push_neg at h
    have h1 := mul_lt_mul_of_pos_right h hq0
    have h2 : 4 * u * q ≤ 4 * u * p := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hgi1 : g * 1 ≤ g * i := mul_le_mul_of_nonneg_left hiR1 hg0.le
  have hgi2 : g * i ≤ g * (q - 1) := mul_le_mul_of_nonneg_left (by linarith) hg0.le
  have hb1 : 3 * u ≤ g * i + u := by linarith
  have hb2 : g * i + u ≤ 2 * Real.pi - 3 * u := by nlinarith
  rcases le_or_gt (g * i + u) Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h hb1
  · have e : Real.cos (g * i + u) = Real.cos (2 * Real.pi - (g * i + u)) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
    rw [e]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1000000 in
/-- Every exit w = a(1 + ρ(ϑ − 1)), ρ^q = 1, ρ ≠ 1, satisfies ‖1 + ρ(ϑ − 1)‖·(δ − 1) > 1, δ = 2cos(π/(2p)). -/
lemma tip_exit (p q : ℕ) (hpq : p = q + 1) (hq6 : 6 ≤ q) (ϑ : ℂ)
    (hϑre : ϑ.re = -Real.cos (Real.pi / p)) (hϑim : ϑ.im = -Real.sin (Real.pi / p))
    (ρ : ℂ) (hρ : ρ ^ q = 1) (hρ1 : ρ ≠ 1) :
    1 < ‖1 + ρ * (ϑ - 1)‖ * (2 * Real.cos (Real.pi / (2 * p)) - 1) := by
  have hpi := Real.pi_pos
  have hzq := Complex.isPrimitiveRoot_exp q (by omega)
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨i, hiq, hi⟩ := hzq.eq_pow_of_pow_eq_one hρ
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, pow_zero] at hi; exact absurd hi.symm hρ1
    · exact h
  have hρe : ρ = Complex.exp (((2 * Real.pi * i / q : ℝ) : ℂ) * I) := by
    rw [← hi, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 2 * Real.pi * i / q := ⟨_, rfl⟩
  rw [← hγ] at hρe
  have hρre : ρ.re = Real.cos γ := by rw [hρe, Complex.exp_ofReal_mul_I_re]
  have hρim : ρ.im = Real.sin γ := by rw [hρe, Complex.exp_ofReal_mul_I_im]
  obtain ⟨hC, hC1, -, hu0⟩ := C_bounds p (by omega)
  have hang := angle_bd p q i hpq hq6 hi1 hiq
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.pi / (2 * p) := ⟨_, rfl⟩
  rw [← hu] at hC hC1 hu0 hang ⊢
  rw [← hγ] at hang
  have hpu : Real.pi / p = 2 * u := by
    rw [hu]
    first
    | ring
    | field_simp
    | (field_simp; ring)
  rw [hpu] at hϑre hϑim
  have hcos2 := Real.cos_two_mul u
  have hsin2 := Real.sin_two_mul u
  have hcos3 := Real.cos_three_mul u
  have hcosadd := Real.cos_add γ u
  have hpS := Real.sin_sq_add_cos_sq u
  have hγS := Real.sin_sq_add_cos_sq γ
  have hvre : (ρ * (ϑ - 1)).re = -2 * Real.cos u * Real.cos (γ + u) := by
    simp only [mul_re, sub_re, sub_im, one_re, one_im]
    rw [hρre, hρim, hϑre, hϑim, hcos2, hsin2, hcosadd]
    ring
  have hvn : normSq (ρ * (ϑ - 1)) = 4 * Real.cos u ^ 2 := by
    rw [map_mul, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im]
    rw [hρre, hρim, hϑre, hϑim, hcos2, hsin2]
    linear_combination (4 * Real.cos u ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2)) * hγS +
      4 * Real.cos u ^ 2 * hpS
  have hn1 : normSq (1 + ρ * (ϑ - 1)) = 1 + 2 * (ρ * (ϑ - 1)).re + normSq (ρ * (ϑ - 1)) := by
    simp only [normSq_apply, add_re, add_im, one_re, one_im]; ring
  have hsq : ‖1 + ρ * (ϑ - 1)‖ ^ 2 = 1 + 4 * Real.cos u ^ 2 - 4 * Real.cos u * Real.cos (γ + u) := by
    rw [sqn, hn1, hvre, hvn]
    ring
  set C := Real.cos u with hCdef
  set s := ‖1 + ρ * (ϑ - 1)‖ with hsdef
  have hC0 : 0 ≤ C := by linarith
  have hs2 : 1 + 16 * C ^ 2 - 16 * C ^ 4 ≤ s ^ 2 := by
    rw [hsq]
    rw [hcos3] at hang
    have := mul_le_mul_of_nonneg_left hang hC0
    linarith
  have e1 : (97 / 100 : ℝ) * (197 / 100) ≤ C * (1 + C) :=
    mul_le_mul hC (by linarith) (by norm_num) (by linarith)
  have e2 : (94 / 100 : ℝ) ^ 2 ≤ (2 * C - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have e3 : (97 / 100 : ℝ) * (197 / 100) * (94 / 100) ^ 2 ≤ C * (1 + C) * (2 * C - 1) ^ 2 :=
    mul_le_mul e1 e2 (by norm_num) (by positivity)
  have e4 : 0 < 4 * C * (1 + C) * (2 * C - 1) ^ 2 - 1 := by linarith
  have key : (1 + 16 * C ^ 2 - 16 * C ^ 4) * (2 * C - 1) ^ 2 - 1 =
      (1 - C) * (4 * C * (4 * C * (1 + C) * (2 * C - 1) ^ 2 - 1)) := by ring
  have hpos : 0 < (1 - C) * (4 * C * (4 * C * (1 + C) * (2 * C - 1) ^ 2 - 1)) :=
    mul_pos (by linarith) (mul_pos (by linarith) e4)
  have hpoly : 1 < s ^ 2 * (2 * C - 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hs2 (sq_nonneg (2 * C - 1))
    linarith
  have hs0 : 0 ≤ s := norm_nonneg _
  have h2C : 0 < 2 * C - 1 := by linarith
  by_contra h
  push_neg at h
  have hy0 : 0 ≤ s * (2 * C - 1) := mul_nonneg hs0 h2C.le
  have := mul_le_mul h h hy0 zero_le_one
  linarith

/-- Partial converse of `partB`: if every exit escapes (‖1 + ρ(ϑ − 1)‖(δ − 1) > 1), then (ϑ − 1)^q is a Misiurewicz
point of (w − c)^q = z^(q+1), with the strictly preperiodic orbit 0, c, ϑc, ϑc, …. -/
lemma tipA (p q : ℕ) (hpq : p = q + 1) (hq : 1 ≤ q) (ϑ : ℂ) (hϑp : ϑ ^ p = 1) (δ : ℝ)
    (hδ1 : 1 < δ) (hδ2 : δ ≤ 2) (hδ : ‖ϑ - 1‖ = δ)
    (hexit : ∀ ρ : ℂ, ρ ^ q = 1 → ρ ≠ 1 → 1 < ‖1 + ρ * (ϑ - 1)‖ * (δ - 1)) :
    IsMisiurewicz p q ((ϑ - 1) ^ q) := by
  subst hpq
  obtain ⟨b, hbdef⟩ : ∃ b, b = (ϑ - 1) ^ q := ⟨_, rfl⟩
  rw [← hbdef]
  have hϑ1 : ϑ - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hδ; linarith
  have hϑ0 : ϑ ≠ 0 := by
    intro h; rw [h, zero_pow (by omega : q + 1 ≠ 0)] at hϑp; exact zero_ne_one hϑp
  have hb0 : b ≠ 0 := by rw [hbdef]; exact pow_ne_zero q hϑ1
  have hbn : ‖b‖ = δ ^ q := by rw [hbdef, norm_pow, hδ]
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hkey : ((ϑ - 1) * b) ^ q = b ^ (q + 1) := by rw [mul_pow, ← hbdef]; ring
  have hϑb : (ϑ * b) ^ (q + 1) = b ^ (q + 1) := by rw [mul_pow, hϑp, one_mul]
  have hfix : (ϑ * b - b) ^ q = b ^ (q + 1) := by
    rw [show ϑ * b - b = (ϑ - 1) * b by ring, hkey]
  -- escape: from modulus ≥ R0 ≥ ‖b‖ the modulus grows by at least R0(δ − 1) − ‖b‖
  have hesc : ∀ R0 : ℝ, ‖b‖ ≤ R0 → ∀ z w : ℂ, R0 ≤ ‖z‖ → (w - b) ^ q = z ^ (q + 1) →
      ‖z‖ + (R0 * (δ - 1) - ‖b‖) ≤ ‖w‖ := by
    intro R0 hR0 z w hz hw
    have ht : ‖b‖ ≤ ‖z‖ := le_trans hR0 hz
    have hX : ‖w - b‖ ^ q = ‖z‖ ^ (q + 1) := by rw [← norm_pow, ← norm_pow, hw]
    have h1 : (‖z‖ * δ) ^ q ≤ ‖w - b‖ ^ q := by
      rw [hX, mul_pow, pow_succ, ← hbn]
      exact mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg _) _)
    have h2 : ‖z‖ * δ ≤ ‖w - b‖ := by
      by_contra h
      push_neg at h
      have : ‖w - b‖ ^ q < (‖z‖ * δ) ^ q := by
        first
        | exact pow_lt_pow_left₀ h (norm_nonneg _) (by omega)
        | exact pow_lt_pow_left h (norm_nonneg _) (by omega)
      linarith
    have h3 : ‖w - b‖ ≤ ‖w‖ + ‖b‖ := norm_sub_le w b
    have h4 : R0 * (δ - 1) ≤ ‖z‖ * (δ - 1) := mul_le_mul_of_nonneg_right hz (by linarith)
    nlinarith
  have hunb : ∀ u : ℕ → ℂ, IsCriticalOrbit (q + 1) q b u → ∀ (N : ℕ) (R0 : ℝ), ‖b‖ ≤ R0 →
      ‖b‖ < R0 * (δ - 1) → R0 ≤ ‖u N‖ → ¬ OrbitBounded u := by
    intro u hu N R0 hR0 hη hN
    obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = R0 * (δ - 1) - ‖b‖ := ⟨_, rfl⟩
    have hη0 : 0 < η := by linarith
    have key : ∀ k : ℕ, ‖u N‖ + k * η ≤ ‖u (N + k)‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk0 : (0 : ℝ) ≤ k * η := by positivity
        have hR : R0 ≤ ‖u (N + k)‖ := by linarith
        have := hesc R0 hR0 (u (N + k)) (u (N + k + 1)) hR (hu.2 (N + k))
        rw [show N + (k + 1) = N + k + 1 by omega]
        push_cast
        linarith
    rintro ⟨R, hR⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ((R - ‖u N‖) / η)
    have h1 := key k
    have h2 := hR (N + k)
    have h3 : R - ‖u N‖ < k * η := by rwa [div_lt_iff₀ hη0] at hk
    linarith
  have himg : ∀ u : ℕ → ℂ, IsCriticalOrbit (q + 1) q b u → OrbitBounded u → ∀ n,
      (u (n + 1) - b) ^ q = b ^ (q + 1) → u (n + 1) = ϑ * b := by
    intro u hu hbd n h
    obtain ⟨v, hv⟩ : ∃ v, v = (ϑ - 1) * b := ⟨_, rfl⟩
    have hv0 : v ≠ 0 := by rw [hv]; exact mul_ne_zero hϑ1 hb0
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (u (n + 1) - b) / v := ⟨_, rfl⟩
    have hρv : u (n + 1) = b + ρ * v := by rw [hρ, div_mul_cancel₀ _ hv0]; ring
    have hρq : ρ ^ q = 1 := by
      rw [hρ, div_pow, h, ← hkey, ← hv, div_self (pow_ne_zero q hv0)]
    by_cases hρ1 : ρ = 1
    · rw [hρv, hρ1, hv]; ring
    · exfalso
      have hs := hexit ρ hρq hρ1
      have hw : u (n + 1) = b * (1 + ρ * (ϑ - 1)) := by rw [hρv, hv]; ring
      have hwn : ‖u (n + 1)‖ = ‖b‖ * ‖1 + ρ * (ϑ - 1)‖ := by rw [hw, norm_mul]
      obtain ⟨s, hsdef⟩ : ∃ s, s = ‖1 + ρ * (ϑ - 1)‖ := ⟨_, rfl⟩
      rw [← hsdef] at hs hwn
      have hs0 : 0 ≤ s := by rw [hsdef]; exact norm_nonneg _
      have hs1 : 1 ≤ s := by nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 2 - δ)]
      have hR0 : ‖b‖ ≤ ‖u (n + 1)‖ := by
        rw [hwn]; nlinarith [mul_le_mul_of_nonneg_left hs1 hbpos.le]
      have hη : ‖b‖ < ‖u (n + 1)‖ * (δ - 1) := by
        rw [hwn]
        have := mul_lt_mul_of_pos_left hs hbpos
        nlinarith
      exact hunb u hu (n + 1) _ hR0 hη le_rfl hbd
  have hz0 : (b - b) ^ q = (0 : ℂ) ^ (q + 1) := by
    rw [sub_self, zero_pow (by omega : q ≠ 0), zero_pow (by omega : q + 1 ≠ 0)]
  have o1_0 : orb1 ϑ b 0 = 0 := by rw [orb1, if_pos rfl]
  have o1_1 : orb1 ϑ b 1 = b := by rw [orb1, if_neg (by norm_num : (1 : ℕ) ≠ 0), if_pos rfl]
  have o1_n : ∀ n, orb1 ϑ b (n + 2) = ϑ * b := by
    intro n
    rw [orb1, if_neg (by omega : n + 2 ≠ 0), if_neg (by omega : n + 2 ≠ 1)]
  have c1 : IsCriticalOrbit (q + 1) q b (orb1 ϑ b) := by
    refine ⟨o1_0, fun n => ?_⟩
    rcases n with _ | _ | n
    · show (orb1 ϑ b 1 - b) ^ q = (orb1 ϑ b 0) ^ (q + 1)
      rw [o1_1, o1_0]; exact hz0
    · show (orb1 ϑ b (0 + 2) - b) ^ q = (orb1 ϑ b 1) ^ (q + 1)
      rw [o1_n, o1_1]; exact hfix
    · show (orb1 ϑ b ((n + 1) + 2) - b) ^ q = (orb1 ϑ b (n + 2)) ^ (q + 1)
      rw [o1_n, o1_n, hϑb]; exact hfix
  have b1 : OrbitBounded (orb1 ϑ b) := by
    refine ⟨‖b‖ + ‖ϑ * b‖, fun n => ?_⟩
    have p1 := norm_nonneg b
    have p2 := norm_nonneg (ϑ * b)
    rcases n with _ | _ | n
    · rw [o1_0, norm_zero]; linarith
    · show ‖orb1 ϑ b 1‖ ≤ _
      rw [o1_1]; linarith
    · show ‖orb1 ϑ b (n + 2)‖ ≤ _
      rw [o1_n]; linarith
  have huniq : ∀ u, IsCriticalOrbit (q + 1) q b u → OrbitBounded u → u = orb1 ϑ b := by
    intro u hu hbd
    have h1 : u 1 = b := by
      have h0 : (u 1 - b) ^ q = (u 0) ^ (q + 1) := hu.2 0
      rw [hu.1, zero_pow (by omega : q + 1 ≠ 0)] at h0
      exact sub_eq_zero.1 ((pow_eq_zero_iff (by omega : q ≠ 0)).1 h0)
    have h2 : ∀ n, u (n + 2) = ϑ * b := by
      intro n
      induction n with
      | zero =>
        apply himg u hu hbd 1
        have h' : (u (1 + 1) - b) ^ q = (u 1) ^ (q + 1) := hu.2 1
        rw [h1] at h'
        exact h'
      | succ k ih =>
        apply himg u hu hbd (k + 2)
        have h' : (u (k + 2 + 1) - b) ^ q = (u (k + 2)) ^ (q + 1) := hu.2 (k + 2)
        rw [ih, hϑb] at h'
        exact h'
    funext n
    rcases n with _ | _ | n
    · rw [o1_0, hu.1]
    · show u 1 = orb1 ϑ b 1
      rw [o1_1, h1]
    · show u (n + 2) = orb1 ϑ b (n + 2)
      rw [o1_n, h2]
  refine ⟨⟨orb1 ϑ b, ⟨c1, b1⟩, fun u hu => huniq u hu.1 hu.2⟩, fun u hu hb => ?_⟩
  rw [huniq u hu hb]
  refine ⟨⟨2, 1, by norm_num, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    show orb1 ϑ b ((m + 1) + 2) = orb1 ϑ b (m + 2)
    rw [o1_n, o1_n]
  · rintro ⟨n, hn, hper⟩
    rcases n with _ | _ | n
    · omega
    · have h : orb1 ϑ b 1 = orb1 ϑ b 0 := hper 0
      rw [o1_1, o1_0] at h; exact hb0 h
    · have h : orb1 ϑ b (n + 2) = orb1 ϑ b 0 := hper 0
      rw [o1_n, o1_0] at h; exact mul_ne_zero hϑ0 hb0 h

/-- The tip a = (ζ_p^((p+1)/2) − 1)^(p−1) is a Misiurewicz point for every odd p ≥ 7 (Theorem A(2) of the paper
in this case). -/
theorem uniform_tip_misiurewicz (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) :
    IsMisiurewicz p (p - 1) ((zp p ^ ((p + 1) / 2) - 1) ^ (p - 1)) := by
  obtain ⟨hδ, hre, him⟩ := theta_norm p hp hodd
  obtain ⟨hC, hC1, -, -⟩ := C_bounds p hp
  have hϑp : (zp p ^ ((p + 1) / 2)) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, (zp_prim p (by omega)).pow_eq_one, one_pow]
  exact tipA p (p - 1) (by omega) (by omega) _ hϑp _ (by linarith) (by linarith) hδ
    (fun ρ hρ hρ1 => tip_exit p (p - 1) (by omega) (by omega) _ hre him ρ hρ hρ1)

/-- For every odd p ≥ 7: the tip a is a Misiurewicz point, a' = (ζ_p − 1)^(p−1) is a Galois conjugate of a, and a'
is not a Misiurewicz point (a negative answer to Question 1.1 at (p, p − 1)). -/
theorem uniform_counterexample (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) :
    let ζp : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    let a : ℂ := (ζp ^ ((p + 1) / 2) - 1) ^ (p - 1)
    let a' : ℂ := (ζp - 1) ^ (p - 1)
    IsIntegral ℚ a ∧ aeval a' (minpoly ℚ a) = 0 ∧ IsMisiurewicz p (p - 1) a ∧
      ¬ IsMisiurewicz p (p - 1) a' := by
  intro ζp a a'
  obtain ⟨h1, h2, h3⟩ := uniform_core p hp hodd
  exact ⟨h1, h2, uniform_tip_misiurewicz p hp hodd, h3⟩

end Misiurewicz

#print axioms Misiurewicz.uniform_counterexample
#print axioms Misiurewicz.uniform_tip_misiurewicz
#print axioms Misiurewicz.uniform_nonMisiurewicz_conjugate
#print axioms Misiurewicz.tipA
#print axioms Misiurewicz.tip_exit
#print axioms Misiurewicz.angle_bd
#print axioms Misiurewicz.theta_norm
