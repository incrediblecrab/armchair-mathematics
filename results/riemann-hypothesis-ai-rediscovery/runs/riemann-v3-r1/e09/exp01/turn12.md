```lean
open scoped BigOperators

noncomputable def dyadicSamplingStep : ℂ :=
  ((2 * Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I

noncomputable def dyadicSamplePhase (v : ℝ) : ℂ :=
  Complex.exp (((-(2 * (Real.pi * v)) : ℝ) : ℂ) * Complex.I)

noncomputable def dyadicSampleQ (s : ℂ) : ℂ :=
  Complex.exp ((Real.log 2 : ℂ) * (-s))

noncomputable def dyadicSampleG (s : ℂ) (K n : ℕ) : ℂ :=
  (-1 : ℂ)^(n-1) * (n : ℂ)^(-s) *
    ∑ k ∈ Finset.range K, dyadicSamplePhase (Real.log (n : ℝ) / Real.log 2)^k

theorem dyadic_sample_exp_nat_mul (k : ℕ) (z : ℂ) :
    Complex.exp ((k : ℂ)*z) = Complex.exp z ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, Complex.exp_add, ih, pow_succ]

theorem dyadic_sample_shift_power {x : ℝ} (hx : 0 < x) (s : ℂ) (k : ℕ) :
    (x : ℂ)^(-(s + (k : ℂ)*dyadicSamplingStep)) =
      (x : ℂ)^(-s) * dyadicSamplePhase (Real.log x / Real.log 2)^k := by
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hL : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simp only [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log hx.le]
  rw [dyadicSamplePhase, ← dyadic_sample_exp_nat_mul, ← Complex.exp_add]
  congr 1
  unfold dyadicSamplingStep
  push_cast
  field_simp [hL] <;> ring

theorem dyadic_sample_switch_sums (s : ℂ) (K X : ℕ) :
    (∑ k ∈ Finset.range K, ∑ i ∈ Finset.range X,
      (-1 : ℂ)^i * ((i : ℂ)+1)^(-(s + (k : ℂ)*dyadicSamplingStep))) =
      ∑ i ∈ Finset.range X, dyadicSampleG s K (i+1) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dyadicSampleG, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h := dyadic_sample_shift_power (show 0 < (i : ℝ)+1 by positivity) s k
  simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] at h
  rw [h, mul_assoc]

theorem dyadic_sample_resonant_phase (j : ℕ) :
    dyadicSamplePhase (Real.log ((2 : ℝ)^j) / Real.log 2) = 1 := by
  rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨-(j : ℤ), ?_⟩
  push_cast
  ring

theorem dyadic_sample_qpow (j : ℕ) (s : ℂ) :
    (((2 : ℕ)^j : ℕ) : ℂ)^(-s) = dyadicSampleQ s ^ j := by
  have hp : 0 < (2 : ℝ)^j := by positivity
  have h : (((2 : ℕ)^j : ℕ) : ℂ) = (((2 : ℝ)^j : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    ← Complex.ofReal_log hp.le, Real.log_pow, dyadicSampleQ, ← dyadic_sample_exp_nat_mul]
  push_cast
  ring_nf

theorem dyadic_sample_resonant_sum (s : ℂ) (K J : ℕ) :
    (∑ j ∈ Finset.range (J+1), dyadicSampleG s K (2^j)) =
      (K : ℂ) * (1 - ∑ j ∈ Finset.range J, dyadicSampleQ s ^ (j+1)) := by
  have term (j : ℕ) : dyadicSampleG s K (2^j) =
      (-1 : ℂ)^(2^j-1 : ℕ) * dyadicSampleQ s ^ j * (K : ℂ) := by
    unfold dyadicSampleG
    rw [dyadic_sample_qpow]
    simp only [Nat.cast_pow, Nat.cast_ofNat, dyadic_sample_resonant_phase,
      one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have sign (j : ℕ) : (-1 : ℂ)^((2 : ℕ)^(j+1)-1) = -1 := by
    have h : (2 : ℕ)^(j+1)-1 = 2*(2^j-1)+1 := by
      rw [pow_succ]
      have := pow_pos (by decide : 0 < (2 : ℕ)) j
      omega
    rw [h, pow_succ, pow_mul]
    norm_num
  rw [Finset.sum_range_succ']
  simp_rw [term, sign]
  simp only [pow_zero, Nat.sub_self, mul_one, one_mul]
  rw [← Finset.sum_mul]
  simp only [neg_one_mul, Finset.sum_neg_distrib]
  ring

theorem dyadic_sample_resonant_remainder {q : ℂ} (hq : q ≠ 1) (J : ℕ) :
    (1 - ∑ j ∈ Finset.range J, q^(j+1)) - (1-2*q)/(1-q) = q^(J+1)/(1-q) := by
  have hn := sub_ne_zero.mpr hq.symm
  have h : (∑ j ∈ Finset.range J, q^(j+1)) = (∑ j ∈ Finset.range J, q^j)*q := by
    simp only [pow_succ, Finset.sum_mul]
  apply (eq_div_iff hn).2
  rw [sub_mul, div_mul_cancel₀ _ hn, h, pow_succ]
  linear_combination q * (geom_sum_mul q J)

theorem dyadic_sample_shift_q (s : ℂ) (k : ℕ) :
    dyadicSampleQ (s + (k : ℂ)*dyadicSamplingStep) = dyadicSampleQ s := by
  have h := dyadic_sample_shift_power (by norm_num : 0 < (2 : ℝ)) s k
  have hp : dyadicSamplePhase (Real.log 2 / Real.log 2) = 1 := by
    simpa using dyadic_sample_resonant_phase 1
  simp only [hp, one_pow, mul_one, Complex.cpow_def_of_ne_zero
    (show ((2 : ℝ) : ℂ) ≠ 0 by norm_num), ← Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)] at h
  exact h

theorem dyadic_sample_q_norm (s : ℂ) : ‖dyadicSampleQ s‖ = (2 : ℝ)^(-s.re) := by
  simp only [dyadicSampleQ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, zero_mul, sub_zero,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem dyadic_sample_denominators {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) :
    ‖dyadicSampleQ s‖ < 1 ∧ 1 - 2*dyadicSampleQ s ≠ 0 := by
  constructor
  · rw [dyadic_sample_q_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  · intro he
    have hn := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one, norm_mul, dyadic_sample_q_norm] at hn
    norm_num at hn
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show (-1 : ℝ) < -s.re by linarith)
    rw [Real.rpow_neg_one] at h
    linarith

theorem dyadic_sample_weighted_endpoint
    (hend : ∀ (j K : ℕ) {x : ℝ}, (2 : ℝ)^j ≤ x → x ≤ 2 * (2 : ℝ)^j →
      min (x - 2^j) (2 * 2^j - x) *
        ‖∑ k ∈ Finset.range K, dyadicSamplePhase (Real.log x / Real.log 2)^k‖ ≤
        (2 : ℝ)^j * Real.log 2)
    {s : ℂ} (hs : 0 < s.re) (j K n : ℕ)
    (hl : 2^j < n) (hu : n < 2*2^j) :
    min ((n : ℝ)-(2 : ℝ)^j) (2*(2 : ℝ)^j-(n : ℝ)) * ‖dyadicSampleG s K n‖ ≤
      Real.log 2 * ((2 : ℝ)^(1-s.re))^j := by
  let A : ℝ := 2^j
  let D := min ((n : ℝ)-A) (2*A-(n : ℝ))
  let G := ‖∑ k ∈ Finset.range K, dyadicSamplePhase (Real.log (n : ℝ) / Real.log 2)^k‖
  have ha : 0 < A := by dsimp [A]; positivity
  have hx : A ≤ (n : ℝ) := by dsimp [A]; exact_mod_cast hl.le
  have hx' : (n : ℝ) ≤ 2*A := by dsimp [A]; exact_mod_cast hu.le
  have hn := ha.trans_le hx
  have hD : 0 ≤ D := le_min (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')
  have hG : 0 ≤ G := norm_nonneg _
  have hg : D * G ≤ A * Real.log 2 := hend j K hx hx'
  have hw : (n : ℝ)^(-s.re) ≤ A^(-s.re) :=
    Real.rpow_le_rpow_of_nonpos ha hx (by linarith)
  have hc : ‖(n : ℂ)^(-s)‖ = (n : ℝ)^(-s.re) := by
    simpa only [Complex.ofReal_natCast, Complex.neg_re] using
      Complex.norm_cpow_eq_rpow_re_of_pos hn (-s)
  have hnorm : ‖dyadicSampleG s K n‖ = (n : ℝ)^(-s.re) * G := by
    simp only [dyadicSampleG, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hc, G]
  rw [hnorm]
  change D * (_ * G) ≤ _
  calc
    _ = (n : ℝ)^(-s.re) * (D*G) := by ring
    _ ≤ A^(-s.re) * (A * Real.log 2) :=
      mul_le_mul hw hg (mul_nonneg hD hG) (Real.rpow_nonneg ha.le _)
    _ = _ := by
      rw [← dyadic_rpow_two, show 1-s.re = -s.re+1 by ring,
        Real.rpow_add ha, Real.rpow_one]
      dsimp only [A]
      ring

section

variable (htr : ∀ {z : ℂ}, 0 < z.re → z.re < 1 → ∀ {N : ℕ}, 0 < N →
  ‖(1-2*dyadicSampleQ z) * riemannZeta z -
    ∑ i ∈ Finset.range (2*N), (-1 : ℂ)^i * ((i : ℂ)+1)^(-z)‖ ≤
    (‖z‖ / z.re) * (N : ℝ)^(-z.re))

theorem dyadic_sample_total_truncation
    {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) (K : ℕ) {N : ℕ} (hN : 0 < N) :
    ‖(1-2*dyadicSampleQ s) * (∑ k ∈ Finset.range K,
        riemannZeta (s + (k : ℂ)*dyadicSamplingStep)) -
      ∑ i ∈ Finset.range (2*N), dyadicSampleG s K (i+1)‖ ≤
      (K : ℝ) * (((‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖) / s.re) * (N : ℝ)^(-s.re)) := by
  let z (k : ℕ) := s + (k : ℂ)*dyadicSamplingStep
  have hsre : dyadicSamplingStep.re = 0 := by
    simp only [dyadicSamplingStep, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_self]
  have hre (k : ℕ) : (z k).re = s.re := by
    simp [z, Complex.add_re, Complex.mul_re, hsre]
  have hb (k : ℕ) (hk : k ∈ Finset.range K) : ‖z k‖ ≤ ‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖ := by
    refine (norm_add_le s ((k : ℂ)*dyadicSamplingStep)).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    have hk' : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
    linarith only [mul_le_mul_of_nonneg_right hk' (norm_nonneg dyadicSamplingStep)]
  have hterm (k : ℕ) (hk : k ∈ Finset.range K) :
      ‖(1-2*dyadicSampleQ s) * riemannZeta (z k) -
        ∑ i ∈ Finset.range (2*N), (-1 : ℂ)^i * ((i : ℂ)+1)^(-(z k))‖ ≤
        ((‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖) / s.re) * (N : ℝ)^(-s.re) := by
    have H := htr (z := z k) (by rwa [hre]) (by rwa [hre]) hN
    rw [show dyadicSampleQ (z k) = dyadicSampleQ s from dyadic_sample_shift_q s k, hre] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hb k hk) hl.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [← dyadic_sample_switch_sums, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by simp))

variable (hend : ∀ (j K : ℕ) {x : ℝ}, (2 : ℝ)^j ≤ x → x ≤ 2 * (2 : ℝ)^j →
  min (x - 2^j) (2 * 2^j - x) *
    ‖∑ k ∈ Finset.range K, dyadicSamplePhase (Real.log x / Real.log 2)^k‖ ≤
    (2 : ℝ)^j * Real.log 2)
variable (hoff : ∀ (g : ℕ → ℂ) {C r : ℝ}, 0 ≤ C → 1 < r →
  (∀ j n : ℕ, 2^j < n → n < 2*2^j →
    min ((n : ℝ) - (2 : ℝ)^j) (2*(2 : ℝ)^j - (n : ℝ)) * ‖g n‖ ≤ C*r^j) →
  ∀ J : ℕ, ‖(∑ n ∈ Finset.range (2^J), g (n+1)) -
    ∑ j ∈ Finset.range (J+1), g (2^j)‖ ≤
    2*C*(1+(J : ℝ)*Real.log 2) * r^J / (r-1))

include htr hend hoff in
theorem dyadic_sample_finite_error {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1)
    {K : ℕ} (hK : 0 < K) (a : ℕ) :
    let q := dyadicSampleQ s
    let r := (2 : ℝ)^(1-s.re)
    let L := Real.log 2
    let J := a+1
    ‖(1-2*q) * ((∑ k ∈ Finset.range K, riemannZeta (s+(k : ℂ)*dyadicSamplingStep)) /
      (K : ℂ) - (1-q)⁻¹)‖ ≤
      ((‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖) / s.re) * ((2 : ℝ)^a)^(-s.re) +
      (2*L*(1+(J : ℝ)*L)*r^J/(r-1))/(K : ℝ) + ‖q‖^(J+1)/‖1-q‖ := by
  dsimp only
  let q := dyadicSampleQ s
  let r := (2 : ℝ)^(1-s.re)
  let J := a+1
  let Z := ∑ k ∈ Finset.range K, riemannZeta (s+(k : ℂ)*dyadicSamplingStep)
  let T := ∑ i ∈ Finset.range (2^J), dyadicSampleG s K (i+1)
  let R := ∑ j ∈ Finset.range (J+1), dyadicSampleG s K (2^j)
  let e := ((‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖) / s.re) * ((2 : ℝ)^a)^(-s.re)
  let b := 2*Real.log 2*(1+(J : ℝ)*Real.log 2)*r^J/(r-1)
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hk' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hq : q ≠ 1 := by
    have h : ‖q‖ < 1 := (dyadic_sample_denominators hl hu).1
    intro he
    simp [he] at h
  have hr : 1 < r := by
    simpa only [r, Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (sub_pos.mpr hu)
  have hnat : 2*(2 : ℕ)^a = 2^J := by simp [J, pow_succ, Nat.mul_comm]
  have hZT : ‖(1-2*q)*Z-T‖ ≤ (K : ℝ)*e := by
    simpa only [hnat, Nat.cast_pow, Nat.cast_ofNat, q, Z, T, e] using
      dyadic_sample_total_truncation htr hl hu K (N := (2 : ℕ)^a) (by positivity)
  have hTR : ‖T-R‖ ≤ b :=
    hoff (dyadicSampleG s K) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hr
      (fun j n => dyadic_sample_weighted_endpoint hend hl j K n) J
  have hR : R = (K : ℂ)*((1-2*q)/(1-q) + q^(J+1)/(1-q)) := by
    rw [show R = _ from dyadic_sample_resonant_sum s K J]
    apply congrArg ((K : ℂ) * ·)
    exact sub_eq_iff_eq_add'.mp (dyadic_sample_resonant_remainder hq J)
  have heq : (1-2*q)*(Z/(K : ℂ) - (1-q)⁻¹) =
      ((1-2*q)*Z-T)/(K : ℂ) + (T-R)/(K : ℂ) + q^(J+1)/(1-q) := by
    rw [hR]
    field_simp [hk', sub_ne_zero.mpr hq.symm] <;> ring
  change ‖(1-2*q)*(Z/(K : ℂ) - (1-q)⁻¹)‖ ≤ e + b/(K : ℝ) + ‖q‖^(J+1)/‖1-q‖
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_div, norm_pow]))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Complex.norm_natCast]
    exact (div_le_iff₀ hk).2 (by simpa only [mul_comm e] using hZT)
  · rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hTR hk.le

end
```
