```lean
open Filter
open scoped Topology BigOperators

noncomputable def dyadicSamplingStep : ℂ :=
  ((2 * Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I

noncomputable def dyadicSamplePhase (v : ℝ) : ℂ :=
  Complex.exp (((-(2 * (Real.pi * v)) : ℝ) : ℂ) * Complex.I)

noncomputable def dyadicSampleQ (s : ℂ) : ℂ :=
  Complex.exp ((Real.log 2 : ℂ) * (-s))

noncomputable def dyadicSampleG (s : ℂ) (K n : ℕ) : ℂ :=
  (-1 : ℂ)^(n-1) * (n : ℂ)^(-s) *
    ∑ k ∈ Finset.range K, dyadicSamplePhase (Real.log (n : ℝ) / Real.log 2)^k

theorem dyadic_sample_total_truncation
    (htr : ∀ {z : ℂ}, 0 < z.re → z.re < 1 → ∀ {N : ℕ}, 0 < N →
      ‖(1-2*dyadicSampleQ z) * riemannZeta z -
        ∑ i ∈ Finset.range (2*N), (-1 : ℂ)^i * ((i : ℂ)+1)^(-z)‖ ≤
        (‖z‖ / z.re) * (N : ℝ)^(-z.re))
    (hswitch : ∀ (s : ℂ) (K X : ℕ),
      (∑ k ∈ Finset.range K, ∑ i ∈ Finset.range X,
        (-1 : ℂ)^i * ((i : ℂ)+1)^(-(s + (k : ℂ)*dyadicSamplingStep))) =
        ∑ i ∈ Finset.range X, dyadicSampleG s K (i+1))
    (hperiod : ∀ (s : ℂ) (k : ℕ),
      dyadicSampleQ (s + (k : ℂ)*dyadicSamplingStep) = dyadicSampleQ s)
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
    rw [show dyadicSampleQ (z k) = dyadicSampleQ s from hperiod s k, hre] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hb k hk) hl.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [← hswitch, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by simp))

theorem dyadic_sample_finite_error_assembly {s : ℂ}
    (htotal : ∀ (K : ℕ) {N : ℕ}, 0 < N →
      ‖(1-2*dyadicSampleQ s) * (∑ k ∈ Finset.range K,
          riemannZeta (s + (k : ℂ)*dyadicSamplingStep)) -
        ∑ i ∈ Finset.range (2*N), dyadicSampleG s K (i+1)‖ ≤
        (K : ℝ) * (((‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖) / s.re) * (N : ℝ)^(-s.re)))
    (hoff : ∀ K J : ℕ,
      ‖(∑ i ∈ Finset.range (2^J), dyadicSampleG s K (i+1)) -
        ∑ j ∈ Finset.range (J+1), dyadicSampleG s K (2^j)‖ ≤
        2*Real.log 2*(1+(J : ℝ)*Real.log 2) * ((2 : ℝ)^(1-s.re))^J /
          ((2 : ℝ)^(1-s.re)-1))
    (hres : ∀ K J : ℕ, (∑ j ∈ Finset.range (J+1), dyadicSampleG s K (2^j)) =
      (K : ℂ) * (1 - ∑ j ∈ Finset.range J, dyadicSampleQ s ^ (j+1)))
    (hq : dyadicSampleQ s ≠ 1)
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
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hnat : 2*(2 : ℕ)^a = 2^J := by simp [J, pow_succ, Nat.mul_comm]
  have hZT : ‖(1-2*q)*Z-T‖ ≤ (K : ℝ)*e := by
    simpa only [hnat, Nat.cast_pow, Nat.cast_ofNat, q, Z, T, e] using
      htotal K (N := (2 : ℕ)^a) (by positivity)
  have hTR : ‖T-R‖ ≤ b := hoff K J
  have hgeom : (1 - ∑ j ∈ Finset.range J, q^(j+1)) - (1-2*q)/(1-q) =
      q^(J+1)/(1-q) := by
    have h : (∑ j ∈ Finset.range J, q^(j+1)) = (∑ j ∈ Finset.range J, q^j)*q := by
      simp only [pow_succ, Finset.sum_mul]
    apply (eq_div_iff hn).2
    rw [sub_mul, div_mul_cancel₀ _ hn, h, pow_succ]
    linear_combination q * (geom_sum_mul q J)
  have hR : R = (K : ℂ)*((1-2*q)/(1-q) + q^(J+1)/(1-q)) := by
    exact (hres K J).trans (congrArg ((K : ℂ) * ·) (sub_eq_iff_eq_add'.mp hgeom))
  have heq : (1-2*q)*(Z/(K : ℂ) - (1-q)⁻¹) =
      ((1-2*q)*Z-T)/(K : ℂ) + (T-R)/(K : ℂ) + q^(J+1)/(1-q) := by
    rw [hR]
    field_simp [hk', hn] <;> ring
  change ‖(1-2*q)*(Z/(K : ℂ) - (1-q)⁻¹)‖ ≤ e + b/(K : ℝ) + ‖q‖^(J+1)/‖1-q‖
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_div, norm_pow]))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Complex.norm_natCast]
    exact (div_le_iff₀ hk).2 (by simpa only [mul_comm e] using hZT)
  · rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hTR hk.le

theorem dyadic_sample_mean_assembly {s : ℂ} (hl : 1/2 < s.re) (hu : s.re < 1)
    (hqn : ‖dyadicSampleQ s‖ = (2 : ℝ)^(-s.re))
    (hc : 1-2*dyadicSampleQ s ≠ 0)
    (hfinite : ∀ {K : ℕ}, 0 < K → ∀ a : ℕ,
      let q := dyadicSampleQ s
      let r := (2 : ℝ)^(1-s.re)
      let L := Real.log 2
      let J := a+1
      ‖(1-2*q) * ((∑ k ∈ Finset.range K, riemannZeta (s+(k : ℂ)*dyadicSamplingStep)) /
        (K : ℂ) - (1-q)⁻¹)‖ ≤
        ((‖s‖ + (K : ℝ)*‖dyadicSamplingStep‖) / s.re) * ((2 : ℝ)^a)^(-s.re) +
        (2*L*(1+(J : ℝ)*L)*r^J/(r-1))/(K : ℝ) + ‖q‖^(J+1)/‖1-q‖)
    (hlimit : ∀ (Z : ℕ → ℂ) {c b : ℂ}, c ≠ 0 →
      ∀ {S H L σ D w : ℝ}, 0 ≤ S → 0 ≤ H → 0 ≤ L → 0 < σ → 0 < D →
      0 ≤ w → w ≤ 1 → 1 < 2*w → 2*w^2 < 1 →
      (∀ K : ℕ, 0 < K → ∀ m : ℕ,
        ‖c*(Z K-b)‖ ≤
          ((S+(K : ℝ)*H)/σ)*w^(2*m) +
          (2*L*(1+(2*(m : ℝ)+1)*L)*(2*w)^(2*m+1)/(2*w-1))/(K : ℝ) +
          w^(2*m+2)/D) → Tendsto Z atTop (𝓝 b)) :
    (1-dyadicSampleQ s)⁻¹ ≠ 0 ∧ Tendsto
      (fun K : ℕ => (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, riemannZeta (s+(k : ℂ)*dyadicSamplingStep))
      atTop (𝓝 (1-dyadicSampleQ s)⁻¹) := by
  let w := (2 : ℝ)^(-s.re)
  let Z (K : ℕ) := (∑ k ∈ Finset.range K, riemannZeta (s+(k : ℂ)*dyadicSamplingStep))/(K : ℂ)
  have hσ : 0 < s.re := by linarith
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have h₂' : (1 : ℝ) < 2 := by norm_num
  have hw : 0 < w := Real.rpow_pos_of_pos h₂ _
  have hw₁ : w < 1 := Real.rpow_lt_one_of_one_lt_of_neg h₂' (neg_lt_zero.mpr hσ)
  have hn : 1-dyadicSampleQ s ≠ 0 := by
    intro he
    have he' : dyadicSampleQ s = 1 := (sub_eq_zero.mp he).symm
    have hn' : ‖dyadicSampleQ s‖ < 1 := hqn.trans_lt hw₁
    simp [he'] at hn'
  have hrw : (2 : ℝ)^(1-s.re) = 2*w := by
    rw [sub_eq_add_neg, Real.rpow_add h₂, Real.rpow_one]
  have hr : 1 < 2*w := by
    rw [← hrw]
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt h₂' (sub_pos.mpr hu)
  have ht : 2*w^2 < 1 := by
    have he : 2*w^2 = (2 : ℝ)^(1-2*s.re) := by
      dsimp only [w]
      rw [show 1-2*s.re = 1+((-s.re)+(-s.re)) by ring, Real.rpow_add h₂,
        Real.rpow_one, Real.rpow_add h₂, pow_two]
    rw [he]
    exact Real.rpow_lt_one_of_one_lt_of_neg h₂' (by linarith)
  have H : Tendsto Z atTop (𝓝 (1-dyadicSampleQ s)⁻¹) := by
    apply hlimit Z hc (S := ‖s‖) (H := ‖dyadicSamplingStep‖) (L := Real.log 2)
      (σ := s.re) (D := ‖1-dyadicSampleQ s‖) (w := w)
      (norm_nonneg _) (norm_nonneg _) (Real.log_nonneg h₂'.le) hσ
      (norm_pos_iff.mpr hn) hw.le hw₁.le hr ht
    intro K hK m
    have he := hfinite hK (2*m)
    dsimp only at he
    rw [dyadic_rpow_two (2*m) (-s.re), hrw, hqn] at he
    simpa only [Z, w, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using he
  refine ⟨inv_ne_zero hn, H.congr' ?_⟩
  apply Filter.Eventually.of_forall
  intro K
  simp only [Z, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]
```
