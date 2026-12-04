```lean
open MeasureTheory Metric Filter Set
open scoped ComplexConjugate Topology

theorem hardy_log_density (z : ℂ) :
    0 ≤ ‖Complex.exp z‖ ^ 2 - 1 - 2 * z.re ∧
    ‖Complex.exp z‖ ^ 2 - 1 - 2 * z.re - ‖Complex.exp z - 1‖ ^ 2 =
      2 * (Complex.exp z - 1 - z).re := by
  constructor
  · rw [Complex.norm_exp, pow_two, ← Real.exp_add]
    linarith only [Real.add_one_le_exp (z.re + z.re)]
  · simp only [Complex.sq_norm, Complex.normSq_sub, map_one, mul_one, Complex.sub_re,
      Complex.one_re]
    ring

theorem hardy_log_fourier_test {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (L T : α → ℂ) (hT : ∀ t, ‖T t‖ ≤ 1)
    (hi : Integrable (fun t => (Complex.exp (L t) - 1 - L t).re) μ)
    (hm : ∫ t, (Complex.exp (L t) - 1 - L t).re ∂μ = 0)
    (he : Integrable (fun t => ‖Complex.exp (L t) - 1‖ ^ 2) μ) :
    ‖∫ t, T t * (↑(2 * (Complex.exp (L t) - 1 - L t).re) : ℂ) ∂μ‖ ≤
      2 * ∫ t, ‖Complex.exp (L t) - 1‖ ^ 2 ∂μ := by
  let D (t : α) := (Complex.exp (L t) - 1 - L t).re
  let E (t : α) := ‖Complex.exp (L t) - 1‖ ^ 2
  change Integrable D μ at hi
  change Integrable E μ at he
  change ∫ t, D t ∂μ = 0 at hm
  change ‖∫ t, T t * (↑(2 * D t) : ℂ) ∂μ‖ ≤ 2 * ∫ t, E t ∂μ
  have hp (t : α) : ‖T t * (↑(2 * D t) : ℂ)‖ ≤ 2 * E t + 2 * D t := by
    obtain ⟨h₁, h₂⟩ := hardy_log_density (L t)
    have hpos : 0 ≤ E t + 2 * D t := by dsimp only [D, E]; linarith only [h₁, h₂]
    have hE : 0 ≤ E t := sq_nonneg _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ 1 * |2 * D t| := mul_le_mul_of_nonneg_right (hT t) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hI := (he.const_mul (2 : ℝ)).add (hi.const_mul (2 : ℝ))
  calc
    _ ≤ ∫ t, 2 * E t + 2 * D t ∂μ :=
      norm_integral_le_of_norm_le hI (Filter.Eventually.of_forall hp)
    _ = _ := by rw [integral_add (he.const_mul _) (hi.const_mul _),
      integral_const_mul, integral_const_mul, hm]; ring

theorem hardy_mode_add_conj {T : ℝ} [Fact (0 < T)]
    (B : C(AddCircle T, ℂ)) (n : ℤ) :
    (∫ t, fourier (-n) t * (↑(2 * (B t).re) : ℂ) ∂AddCircle.haarAddCircle) =
      fourierCoeff B n + conj (fourierCoeff B (-n)) := by
  let μ : Measure (AddCircle T) := AddCircle.haarAddCircle
  have intC (f : AddCircle T → ℂ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (z : ℂ) : (↑(2 * z.re) : ℂ) = z + conj z := by
    apply Complex.ext <;> simp <;> ring
  change _ = (∫ t, fourier (-n) t * B t ∂μ) + conj (∫ t, fourier (- -n) t * B t ∂μ)
  simp only [neg_neg]
  rw [← integral_conj, ← integral_add]
  · apply integral_congr_ae
    filter_upwards with t
    rw [he, mul_add, map_mul, ← fourier_neg]
  · exact intC _ ((fourier (-n)).continuous.mul B.continuous)
  · apply intC
    fun_prop

theorem hardy_series_mode {T : ℝ} [Fact (0 < T)]
    (a : ℕ → ℂ) (ha : Summable (fun j => ‖a j‖)) (B : AddCircle T → ℂ)
    (hB : ∀ t, HasSum (fun j : ℕ => a j * fourier (j : ℤ) t) (B t))
    (n : ℤ) :
    fourierCoeff B n = if 0 ≤ n then a n.toNat else 0 := by
  let μ : Measure (AddCircle T) := AddCircle.haarAddCircle
  let F (j : ℕ) (t : AddCircle T) := fourier (-n) t * (a j * fourier (j : ℤ) t)
  have hu (k : ℤ) (t : AddCircle T) : ‖fourier k t‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm (fourier k) t).trans_eq (fourier_norm k)
  have hi (j : ℕ) : Integrable (F j) μ := by
    have hc : Continuous (F j) :=
      (fourier (-n)).continuous.mul (continuous_const.mul (fourier (j : ℤ)).continuous)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (j : ℕ) (t : AddCircle T) : ‖F j t‖ ≤ ‖a j‖ := calc
    _ = ‖fourier (-n) t‖ * (‖a j‖ * ‖fourier (j : ℤ) t‖) := by simp only [F, norm_mul]
    _ ≤ 1 * (‖a j‖ * 1) :=
      mul_le_mul (hu _ _) (mul_le_mul_of_nonneg_left (hu _ _) (norm_nonneg _))
        (by positivity) zero_le_one
    _ = _ := by ring
  have hs : Summable (fun j => ∫ t, ‖F j t‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun j => integral_nonneg (fun t => norm_nonneg _)) _ ha
    intro j
    simpa [μ] using integral_mono (hi j).norm (integrable_const (‖a j‖)) (hb j)
  have hpoint (t : AddCircle T) : ∑' j, F j t = fourier (-n) t * B t :=
    ((hB t).mul_left _).tsum_eq
  have hint := (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq
  simp only [hpoint] at hint
  have hpair (j : ℕ) : (∫ t, F j t ∂μ) = if (j : ℤ) = n then a j else 0 := by
    calc
      _ = ∫ t : AddCircle T, a j * (fourier (-n) t * fourier (j : ℤ) t) ∂μ := by
        apply integral_congr_ae
        filter_upwards with t
        dsimp only [F]
        ring
      _ = a j * fourierCoeff (fourier (j : ℤ) : C(AddCircle T, ℂ)) n :=
        integral_const_mul ..
      _ = _ := by
        rw [fourierCoeff_fourier]
        by_cases h : (j : ℤ) = n <;> simp [h, Ne.symm]
  change (∫ t, fourier (-n) t * B t ∂μ) = _
  rw [← hint]
  simp_rw [hpair]
  by_cases hn : 0 ≤ n
  · rw [if_pos hn, tsum_eq_single n.toNat]
    · simp [Int.toNat_of_nonneg hn]
    · intro j hj
      have h : (j : ℤ) ≠ n := by omega
      simp [h]
  · have h (j : ℕ) : (j : ℤ) ≠ n := by omega
    simp [hn, h]

theorem hardy_taylor_mode {T : ℝ} [Fact (0 < T)] {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (n : ℤ) :
    fourierCoeff (fun t : AddCircle T => f ((r : ℂ) * fourier 1 t)) n =
      if 0 ≤ n then ((n.toNat.factorial : ℂ)⁻¹ * iteratedDeriv n.toNat f 0) *
        (r : ℂ) ^ n.toNat else 0 := by
  let a (j : ℕ) := ((j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0) * (r : ℂ)^j
  have ht (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      HasSum (fun j : ℕ => ((j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0) * z^j) (f z) := by
    simpa only [smul_eq_mul, sub_zero, mul_assoc, mul_comm, mul_left_comm] using
      Complex.hasSum_taylorSeries_on_ball hf hz
  have hrnorm : ‖(r : ℂ)‖ = r := by simp [Real.norm_eq_abs, abs_of_nonneg hr]
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, hrnorm] using hr1
  have hs : Summable a := (ht _ hz).summable
  apply hardy_series_mode a hs.norm
  intro t
  have hu : ‖fourier 1 t‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm (fourier 1) t).trans_eq (fourier_norm 1)
  have hmem : (r : ℂ) * fourier 1 t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_mul, hrnorm]
    exact (mul_le_of_le_one_right hr hu).trans_lt hr1
  have hp (j : ℕ) : (fourier 1 t)^j = fourier (j : ℤ) t := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]
  simpa only [a, mul_pow, hp, mul_assoc] using ht _ hmem

theorem hardy_radial_log_coefficient {T : ℝ} [Fact (0 < T)] {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (ball 0 1)) (h0 : L 0 = 0)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {n : ℕ} (hn : 0 < n) :
    ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z => Complex.exp (L z) - 1 - L z) 0‖ *
      r ^ n ≤ 2 * ∫ t : AddCircle T,
        ‖Complex.exp (L ((r : ℂ) * fourier 1 t)) - 1‖ ^ 2 ∂AddCircle.haarAddCircle := by
  let f (z : ℂ) := Complex.exp (L z) - 1 - L z
  let p (t : AddCircle T) := (r : ℂ) * fourier 1 t
  let μ : Measure (AddCircle T) := AddCircle.haarAddCircle
  have hrnorm : ‖(r : ℂ)‖ = r := by simp [Real.norm_eq_abs, abs_of_nonneg hr]
  have hu (k : ℤ) (t : AddCircle T) : ‖fourier k t‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm (fourier k) t).trans_eq (fourier_norm k)
  have hp : Continuous p := continuous_const.mul (fourier 1).continuous
  have hmem (t : AddCircle T) : p t ∈ ball (0 : ℂ) 1 := by
    change dist ((r : ℂ) * fourier 1 t) 0 < 1
    rw [dist_zero_right, norm_mul, hrnorm]
    exact (mul_le_of_le_one_right hr (hu 1 t)).trans_lt hr1
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : DifferentiableAt ℂ L z :=
    (hL z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hf : DifferentiableOn ℂ f (ball 0 1) := by
    intro z hz
    have h := hd z hz
    exact (((Complex.differentiableAt_exp.comp z h).sub_const 1).sub h).differentiableWithinAt
  have hc : Continuous (fun t => L (p t)) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (hd _ (hmem t)).continuousAt.comp hp.continuousAt)
  have hcG : Continuous (fun t => Complex.exp (L (p t)) - 1) :=
    (Complex.continuous_exp.comp hc).sub continuous_const
  let B : C(AddCircle T, ℂ) := ⟨fun t => f (p t), hcG.sub hc⟩
  have hmode (k : ℤ) : fourierCoeff B k =
      if 0 ≤ k then ((k.toNat.factorial : ℂ)⁻¹ * iteratedDeriv k.toNat f 0) *
        (r : ℂ)^k.toNat else 0 := hardy_taylor_mode hf hr hr1 k
  have hzero : f 0 = 0 := by simp [f, h0]
  have havg : ∫ t, B t ∂μ = 0 := by
    have hh := hmode 0
    change (∫ t, fourier (-(0 : ℤ)) t * B t ∂μ) = _ at hh
    simpa [fourier_zero, hzero] using hh
  have hiB : Integrable (fun t => B t) μ :=
    B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : ∫ t, (B t).re ∂μ = 0 := by
    calc
      _ = (∫ t, B t ∂μ).re := integral_re hiB
      _ = _ := by simp [havg]
  have hi : Integrable (fun t => (B t).re) μ :=
    (Complex.continuous_re.comp B.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : Integrable (fun t => ‖Complex.exp (L (p t)) - 1‖ ^ 2) μ :=
    (hcG.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb := hardy_log_fourier_test (μ := μ) (fun t => L (p t))
    (fun t => fourier (-(n : ℤ)) t) (hu _) hi hm he
  change ‖∫ t, fourier (-(n : ℤ)) t * (↑(2 * (B t).re) : ℂ) ∂μ‖ ≤ _ at hb
  rw [hardy_mode_add_conj B (n : ℤ), hmode (n : ℤ), hmode (-(n : ℤ))] at hb
  have hn' : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
  simpa [hn', norm_mul, norm_pow, hrnorm, abs_of_nonneg hr, f, p, μ] using hb

theorem hardy_global_log_coefficient {T : ℝ} [Fact (0 < T)] {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (ball 0 1)) (h0 : L 0 = 0) {E : ℝ}
    (hE : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (∫ t : AddCircle T, ‖Complex.exp (L ((r : ℂ) * fourier 1 t)) - 1‖ ^ 2
        ∂AddCircle.haarAddCircle) ≤ E) {n : ℕ} (hn : 0 < n) :
    ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z => Complex.exp (L z) - 1 - L z) 0‖
      ≤ 2 * E := by
  let A := ‖(n.factorial : ℂ)⁻¹ *
    iteratedDeriv n (fun z => Complex.exp (L z) - 1 - L z) 0‖
  have hc : Continuous (fun r : ℝ => A * r ^ n) := continuous_const.mul (continuous_id.pow n)
  have ht : Tendsto (fun r : ℝ => A * r ^ n) (𝓝[<] 1) (𝓝 (A * (1 : ℝ) ^ n)) :=
    hc.continuousWithinAt
  have hp : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hl : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  have hb : ∀ᶠ r : ℝ in 𝓝[<] 1, A * r ^ n ≤ 2 * E := by
    filter_upwards [hp, hl] with r hr hr1
    exact (hardy_radial_log_coefficient (T := T) hL h0 hr.le hr1 hn).trans
      (mul_le_mul_of_nonneg_left (hE r hr.le hr1) (by norm_num))
  simpa only [A, one_pow, mul_one] using le_of_tendsto ht hb
```
