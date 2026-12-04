```lean
open Filter Set
open scoped Topology BigOperators

noncomputable def dyadicEtaPair (n : ℕ) (z : ℂ) : ℂ :=
  ((2*n+1 : ℕ) : ℂ) ^ (-z) - (((2*n+1 : ℕ) : ℂ) + 1) ^ (-z)

noncomputable def dyadicEta (z : ℂ) : ℂ := ∑' n, dyadicEtaPair n z

noncomputable def dyadicEtaFactor (z : ℂ) : ℂ :=
  1 - 2 * Complex.exp ((Real.log 2 : ℂ) * (-z))

theorem dyadic_eta_pair_entire (n : ℕ) : Differentiable ℂ (dyadicEtaPair n) := by
  have h₁ : ((2*n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
  have h₂ : ((2*n+1 : ℕ) : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (2*n+1)+1 ≠ 0 by omega)
  unfold dyadicEtaPair
  simp only [Complex.cpow_def_of_ne_zero h₁, Complex.cpow_def_of_ne_zero h₂]
  fun_prop

theorem dyadic_eta_pair_bound (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖dyadicEtaPair n z‖ ≤ ‖z‖ * ((n : ℝ)+1) ^ (-z.re-1) := by
  have hx : (n : ℝ)+1 ≤ ((2*n+1 : ℕ) : ℝ) := by push_cast; linarith
  simpa only [dyadicEtaPair, Complex.ofReal_natCast] using
    dyadic_cpow_step z (by linarith) (show 0 < (n : ℝ)+1 by positivity) hx

theorem dyadic_eta_weights {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ)+1)^p) := by
  have h : Summable (fun n : ℕ => (n : ℝ)^p) := Real.summable_nat_rpow.mpr hp
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

theorem dyadic_eta_summable {z : ℂ} (hz : 0 < z.re) : Summable (fun n => dyadicEtaPair n z) :=
  ((dyadic_eta_weights (show -z.re-1 < -1 by linarith)).mul_left ‖z‖).of_norm_bounded
    (fun n => dyadic_eta_pair_bound n hz)

theorem dyadic_eta_diff : DifferentiableOn ℂ dyadicEta {z : ℂ | 0 < z.re} := by
  intro s hs
  change 0 < s.re at hs
  let a := s.re / 2
  let R := ‖s‖ + 1
  let U := {z : ℂ | a < z.re} ∩ Metric.ball 0 R
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsu : s ∈ U := by
    refine ⟨show a < s.re by dsimp [a]; linarith, ?_⟩
    simp [Metric.mem_ball, R]
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖dyadicEtaPair n z‖ ≤ R * ((n : ℝ)+1)^(-a-1) := by
    have hz₁ : a < z.re := hz.1
    have hz₂ : ‖z‖ ≤ R := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hz.2).le
    refine (dyadic_eta_pair_bound n (ha.trans hz₁)).trans (mul_le_mul hz₂ ?_ ?_ hR)
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith)
    · positivity
  have hd : DifferentiableOn ℂ dyadicEta U :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((dyadic_eta_weights (show -a-1 < -1 by linarith)).mul_left R)
      (fun n => (dyadic_eta_pair_entire n).differentiableOn) ho hb
  exact ((hd s hsu).differentiableAt (ho.mem_nhds hsu)).differentiableWithinAt

theorem dyadic_eta_even_term (n : ℕ) (z : ℂ) :
    (((2*n+1 : ℕ) : ℂ)+1)^(-z) =
      Complex.exp ((Real.log 2 : ℂ) * (-z)) * ((n : ℂ)+1)^(-z) := by
  let x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have h₂ : 0 < 2*x := by positivity
  have hn : ((2*n+1 : ℕ) : ℂ)+1 = ((2*x : ℝ) : ℂ) := by
    dsimp [x]; push_cast; ring
  have he : (n : ℂ)+1 = (x : ℂ) := by simp [x]
  rw [hn, he, Complex.cpow_def_of_ne_zero (by exact_mod_cast h₂.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log h₂.le, ← Complex.ofReal_log hx.le,
    Real.log_mul (by norm_num) hx.ne', Complex.ofReal_add, add_mul, Complex.exp_add]

theorem dyadic_eta_factor_absolute {z : ℂ} (hz : 1 < z.re) :
    dyadicEta z = dyadicEtaFactor z * riemannZeta z := by
  let f (n : ℕ) := ((n : ℂ)+1)^(-z)
  let q := Complex.exp ((Real.log 2 : ℂ) * (-z))
  have hf : Summable f := by
    apply (dyadic_eta_weights (show -z.re < -1 by linarith)).of_norm_bounded
    intro n
    have h := Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < (n : ℝ)+1 by positivity) (-z)
    exact le_of_eq (by simpa [f] using h)
  have ht : (∑' n, f n) = riemannZeta z := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    apply tsum_congr
    intro n
    have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    simp [f, Complex.cpow_def_of_ne_zero hn, Complex.exp_neg, one_div]
  have hid (N : ℕ) : ∑ n ∈ Finset.range N, dyadicEtaPair n z =
      (∑ n ∈ Finset.range (2*N), f n) - (2*q) * ∑ n ∈ Finset.range N, f n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have ho : dyadicEtaPair N z = f (2*N) - q * f N := by
        rw [dyadicEtaPair, dyadic_eta_even_term]
        simp only [f, q, Nat.cast_add, Nat.cast_one]
      have he : f (2*N+1) = q * f N := dyadic_eta_even_term N z
      rw [show 2*N.succ = 2*N+1+1 by omega]
      simp only [Finset.sum_range_succ, ih, ho, he]
      ring
  have hl : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (riemannZeta z)) := by
    rw [← ht]
    exact hf.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hp : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, dyadicEtaPair n z) atTop
      (𝓝 (riemannZeta z - (2*q) * riemannZeta z)) := by
    simp only [hid]
    exact (hl.comp h2).sub ((tendsto_const_nhds (x := 2*q)).mul hl)
  have H := tendsto_nhds_unique
    (dyadic_eta_summable (show 0 < z.re by linarith)).hasSum.tendsto_sum_nat hp
  change dyadicEta z = riemannZeta z - (2*q) * riemannZeta z at H
  rw [H]
  dsimp only [dyadicEtaFactor, q]
  ring

theorem dyadic_eta_factor_strip {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) :
    dyadicEta s = dyadicEtaFactor s * riemannZeta s := by
  let F (z : ℂ) := dyadicEtaFactor z * riemannZeta z
  have extend {U : Set ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
      (hr : U ⊆ {z : ℂ | 0 < z.re}) (h1 : (1 : ℂ) ∉ U)
      {c : ℂ} (hcu : c ∈ U) (hg : dyadicEta =ᶠ[𝓝 c] F) : EqOn dyadicEta F U := by
    have hF : DifferentiableOn ℂ F U := by
      intro z hz
      have hne : z ≠ 1 := fun e => h1 (e ▸ hz)
      have hd : DifferentiableAt ℂ dyadicEtaFactor z := by unfold dyadicEtaFactor; fun_prop
      exact (hd.mul (differentiableAt_riemannZeta hne)).differentiableWithinAt
    exact ((dyadic_eta_diff.mono hr).analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      (hF.analyticOnNhd ho) hc.isPreconnected hcu hg
  have hR : Convex ℝ {z : ℂ | 0 < z.re} := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have hI : Convex ℝ {z : ℂ | 0 < z.im} := by
    apply convex_halfSpace_gt (f := Complex.im)
    constructor <;> intros <;> simp
  have hL : Convex ℝ {z : ℂ | z.re < 1} := by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  let U := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have HU : EqOn dyadicEta F U := by
    refine extend ho (hR.inter hI) inter_subset_left (by simp [U])
      (c := (⟨2,1⟩ : ℂ)) ?_ ?_
    · exact ⟨by norm_num, by norm_num⟩
    · have h : {w : ℂ | 1 < w.re} ∈ 𝓝 (⟨2,1⟩ : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [h] with w hw
      exact dyadic_eta_factor_absolute hw
  let V := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}
  have hv : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have HV : EqOn dyadicEta F V := by
    refine extend hv (hR.inter hL) inter_subset_left (by simp [V])
      (c := (⟨1/2,1⟩ : ℂ)) ?_ ?_
    · exact ⟨by norm_num, by norm_num⟩
    · have h : (⟨1/2,1⟩ : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
      filter_upwards [ho.mem_nhds h] with w hw
      exact HU hw
  exact HV (show s ∈ V from ⟨hs, ht⟩)

theorem dyadic_eta_real_step {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    σ * (x+1)^(-σ-1) ≤ x^(-σ) - (x+1)^(-σ) := by
  let y := x+1
  have hy : 0 < y := by dsimp [y]; positivity
  have hlog : 1/y ≤ Real.log y - Real.log x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne',
      show x/y-1 = -(1/y) by field_simp [hy.ne']; dsimp [y]; ring] at h
    linarith only [h]
  have he : σ * (1/y) + 1 ≤ Real.exp (σ * (Real.log y - Real.log x)) := by
    linarith only [mul_le_mul_of_nonneg_left hlog hσ.le,
      Real.add_one_le_exp (σ * (Real.log y - Real.log x))]
  have hp : y^(-σ) * Real.exp (σ * (Real.log y - Real.log x)) = x^(-σ) := by
    rw [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hx, ← Real.exp_add]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hy.le (-σ))
  rw [hp] at h
  change σ * y^(-σ-1) ≤ x^(-σ) - y^(-σ)
  rw [show -σ-1 = -σ+(-1) by ring, Real.rpow_add hy, Real.rpow_neg_one]
  simp only [one_div] at h
  linarith only [h]

theorem dyadic_zeta_paired_truncation {z : ℂ} (hz : 0 < z.re) (ht : z.re < 1)
    {N : ℕ} (hN : 0 < N) :
    ‖dyadicEtaFactor z * riemannZeta z - ∑ n ∈ Finset.range N, dyadicEtaPair n z‖ ≤
      (‖z‖ / z.re) * (N : ℝ)^(-z.re) := by
  let C := ‖z‖ / z.re
  let W (k : ℕ) := ((k+N : ℕ) : ℝ)^(-z.re)
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hz.le
  have hc : C * z.re = ‖z‖ := div_mul_cancel₀ _ hz.ne'
  have hb (k : ℕ) : ‖dyadicEtaPair (k+N) z‖ ≤ C * (W k - W (k+1)) := by
    have hx : 0 < ((k+N : ℕ) : ℝ) := by exact_mod_cast (show 0 < k+N by omega)
    have he : ((k+1+N : ℕ) : ℝ) = ((k+N : ℕ) : ℝ)+1 := by push_cast; ring
    calc
      _ ≤ ‖z‖ * (((k+N : ℕ) : ℝ)+1)^(-z.re-1) := dyadic_eta_pair_bound _ hz
      _ = C * (z.re * (((k+N : ℕ) : ℝ)+1)^(-z.re-1)) := by rw [← mul_assoc, hc]
      _ ≤ _ := by
        dsimp only [W]
        rw [he]
        exact mul_le_mul_of_nonneg_left (dyadic_eta_real_step hz hx) hC
  have hfin (j : ℕ) : ‖∑ k ∈ Finset.range j, dyadicEtaPair (k+N) z‖ ≤
      C * (W 0 - W j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact (norm_add_le _ _).trans ((add_le_add ih (hb j)).trans_eq (by ring))
  have htop (j : ℕ) : ‖∑ k ∈ Finset.range j, dyadicEtaPair (k+N) z‖ ≤ C * W 0 :=
    (hfin j).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hC)
  have hs := dyadic_eta_summable hz
  have hshift : Summable (fun k : ℕ => dyadicEtaPair (k+N) z) :=
    (summable_nat_add_iff N).mpr hs
  have hl := le_of_tendsto_of_tendsto' hshift.hasSum.tendsto_sum_nat.norm
    (tendsto_const_nhds (x := C * W 0)) htop
  have he := hs.sum_add_tsum_nat_add N
  change (∑ n ∈ Finset.range N, dyadicEtaPair n z) +
    (∑' k : ℕ, dyadicEtaPair (k+N) z) = dyadicEta z at he
  rw [← dyadic_eta_factor_strip hz ht, ← he, add_sub_cancel_left]
  simpa only [W, Nat.zero_add] using hl

theorem dyadic_zeta_signed_truncation {z : ℂ} (hz : 0 < z.re) (ht : z.re < 1)
    {N : ℕ} (hN : 0 < N) :
    ‖dyadicEtaFactor z * riemannZeta z -
      ∑ i ∈ Finset.range (2*N), (-1 : ℂ)^i * ((i : ℂ)+1)^(-z)‖ ≤
      (‖z‖ / z.re) * (N : ℝ)^(-z.re) := by
  have he (m : ℕ) : ∑ i ∈ Finset.range (2*m), (-1 : ℂ)^i * ((i : ℂ)+1)^(-z) =
      ∑ n ∈ Finset.range m, dyadicEtaPair n z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*m.succ = 2*m+1+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ (n := 2*m), ih, Finset.sum_range_succ (n := m)]
      simp [dyadicEtaPair, pow_succ, pow_mul, sub_eq_add_neg, add_assoc]
  rw [he]
  exact dyadic_zeta_paired_truncation hz ht hN
```
