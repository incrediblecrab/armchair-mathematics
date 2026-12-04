```lean
open Filter
open scoped Topology

theorem hardy_no_radial_atom (v : ℕ → ℂ) (m : ℕ) {c C t : ℝ} (hc : 0 < c)
    (hlo : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^m * ‖v n‖)
    (hhi : ∀ᶠ n : ℕ in atTop,
      ‖v n‖ ≤ C * (n : ℝ) * Real.exp (-(t * (2 * (n : ℝ) - 1)))) :
    t ≤ 0 := by
  by_contra! ht
  let q := Real.exp (-2 * t)
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable (fun n : ℕ => (n : ℝ)^(m+1) * q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one (m+1) hq
  have H := (hs.mul_left (C * Real.exp t)).tendsto_atTop_zero
  have hex (n : ℕ) : Real.exp (-(t * (2 * (n : ℝ) - 1))) = Real.exp t * q^n := by
    dsimp only [q]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hev : ∀ᶠ n : ℕ in atTop, c ≤ (C * Real.exp t) * ((n : ℝ)^(m+1) * q^n) := by
    filter_upwards [hlo, hhi] with n hl hh
    calc
      c ≤ _ := hl
      _ ≤ (n : ℝ)^m * (C * (n : ℝ) * Real.exp (-(t * (2 * (n : ℝ) - 1)))) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by rw [hex, pow_succ]; ring
  have hlt : ∀ᶠ n : ℕ in atTop, (C * Real.exp t) * ((n : ℝ)^(m+1) * q^n) < c :=
    H.eventually (gt_mem_nhds hc)
  obtain ⟨n, hle, hlt'⟩ := (hev.and hlt).exists
  exact hlt'.not_ge hle

noncomputable def hardyRadialPoint (u : ℂ) (n : ℕ) : ℂ :=
  u - (((n : ℝ)⁻¹ : ℝ) : ℂ) * u

theorem hardy_no_atom_at_finite_order {u : ℂ} (hu : ‖u‖ = 1)
    (F G : ℂ → ℂ) (m : ℕ) (hG : ContinuousAt G u) (hGu : G u ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 u, F z = (z-u)^m * G z) {C t : ℝ}
    (hhi : ∀ᶠ n : ℕ in atTop, ‖F (hardyRadialPoint u n)‖ ≤
      C * (n : ℝ) * Real.exp (-(t * (2 * (n : ℝ) - 1)))) : t ≤ 0 := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hi' : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hi
  have hr : Tendsto (hardyRadialPoint u) atTop (𝓝 u) := by
    change Tendsto (fun n : ℕ => u - (((n : ℝ)⁻¹ : ℝ) : ℂ) * u) atTop (𝓝 u)
    simpa only [zero_mul, sub_zero] using
      (tendsto_const_nhds (x := u)).sub (hi'.mul (tendsto_const_nhds (x := u)))
  have hp := norm_pos_iff.mpr hGu
  have hpos : 0 < ‖G u‖ / 2 := by linarith
  apply hardy_no_radial_atom (fun n => F (hardyRadialPoint u n)) m hpos _ hhi
  have hg := ((hG.tendsto.comp hr).norm).eventually
    (lt_mem_nhds (show ‖G u‖ / 2 < ‖G u‖ by linarith))
  filter_upwards [hr.eventually hfac, hg, eventually_gt_atTop (0 : ℕ)] with n he hn hn0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hd : ‖hardyRadialPoint u n - u‖ = (n : ℝ)⁻¹ := by
    rw [show hardyRadialPoint u n - u = -((((n : ℝ)⁻¹ : ℝ) : ℂ) * u) by
      unfold hardyRadialPoint; ring, norm_neg, norm_mul, hu, mul_one]
    simp
  rw [he, norm_mul, norm_pow, hd, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn'.ne',
    one_pow, one_mul]
  exact le_of_lt hn

noncomputable def hardyZetaFitSymbol (w : ℂ) : ℂ :=
  if w = 0 then 1 else w * riemannZeta ((1-w)⁻¹)

theorem hardy_nat_zeta_norm {n : ℕ} (hn : 1 < n) : 1 ≤ ‖riemannZeta (n : ℂ)‖ := by
  let f (k : ℕ) : ℝ := 1 / (k : ℝ)^n
  have hs : Summable f := Real.summable_one_div_nat_pow.mpr hn
  have hsum : HasSum (fun k : ℕ => 1 / (k : ℂ)^n) ((∑' k, f k : ℝ) : ℂ) := by
    simpa [f] using Complex.ofRealCLM.hasSum hs.hasSum
  have hle : 1 ≤ ∑' k, f k := by
    have ht := hs.le_tsum 1 (fun k _ => show 0 ≤ f k by dsimp [f]; positivity)
    simpa [f] using ht
  rw [zeta_nat_eq_tsum_of_gt_one hn, hsum.tsum_eq]
  simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ∑' k, f k by linarith)] using hle

theorem hardy_symbol_no_atom_one {C t : ℝ}
    (hhi : ∀ᶠ n : ℕ in atTop, ‖hardyZetaFitSymbol (hardyRadialPoint 1 n)‖ ≤
      C * (n : ℝ) * Real.exp (-(t * (2 * (n : ℝ) - 1)))) : t ≤ 0 := by
  apply hardy_no_radial_atom (fun n => hardyZetaFitSymbol (hardyRadialPoint 1 n)) 0
    (c := 1/2) (by norm_num) _ hhi
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from hn)
  have hw : (1/2 : ℝ) ≤ 1 - (n : ℝ)⁻¹ := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hn'
    rw [one_div] at h
    linarith [show (1 : ℝ) / n = (n : ℝ)⁻¹ by rw [one_div]]
  have hp : 0 < 1 - (n : ℝ)⁻¹ := by linarith
  have he : hardyRadialPoint 1 n = ((1 - (n : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp [hardyRadialPoint]
  have he0 : hardyRadialPoint 1 n ≠ 0 := by rw [he]; exact_mod_cast hp.ne'
  have hc : (1 - hardyRadialPoint 1 n)⁻¹ = (n : ℂ) := by simp [hardyRadialPoint]
  rw [pow_zero, one_mul, hardyZetaFitSymbol, if_neg he0, hc, norm_mul, he,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  exact hw.trans (le_mul_of_one_le_right hp.le (hardy_nat_zeta_norm hn))

theorem hardy_circle_cayley_re {u : ℂ} (hu : ‖u‖ = 1) (h1 : u ≠ 1) :
    ((1-u)⁻¹).re = 1 / 2 := by
  have hn : 1-u ≠ 0 := sub_ne_zero.mpr h1.symm
  have hd : Complex.normSq (1-u) ≠ 0 := by
    rw [← Complex.sq_norm]
    positivity
  have he : u.re * u.re + u.im * u.im = 1 := by
    simpa only [Complex.normSq_apply, hu, one_pow] using (Complex.sq_norm u).symm
  rw [Complex.inv_re]
  first
  | apply (div_eq_iff hd).mpr
  | rw [← div_eq_mul_inv]; apply (div_eq_iff hd).mpr
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, zero_sub]
  nlinarith only [he]

theorem hardy_zeta_germ_left {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ riemannZeta s ∧ ¬ (∀ᶠ z in 𝓝 s, riemannZeta z = 0) := by
  constructor
  · have hd : DifferentiableOn ℂ riemannZeta ({1} : Set ℂ)ᶜ :=
      fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
    apply hd.analyticOnNhd isClosed_singleton.isOpen_compl
    change s ≠ 1
    rintro rfl
    norm_num at hs
  · intro h
    have hv := (zeta_punctured_nonzero_left hs).and (h.filter_mono nhdsWithin_le_nhds)
    obtain ⟨z, hn, hz⟩ := hv.exists
    exact hn hz

set_option maxHeartbeats 1000000 in
#find analyticOrderAt _ _ = ⊤ ↔ _

set_option maxHeartbeats 1000000 in
#find analyticOrderAt _ _ = (↑(_ : ℕ) : ℕ∞) ↔ _
```
