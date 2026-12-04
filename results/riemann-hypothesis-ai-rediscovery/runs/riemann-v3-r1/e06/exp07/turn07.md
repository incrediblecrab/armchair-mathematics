```lean
open Set Filter
open scoped Topology

noncomputable def mobiusDiskSum (w : ℂ) : ℂ :=
  LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((2 + w) / (1 - w))

theorem mobiusDiskSum_eq_inv {w : ℂ} (hw : 1 < ((2 + w) / (1 - w)).re) :
    mobiusDiskSum w = (riemannZeta ((2 + w) / (1 - w)))⁻¹ := by
  let s : ℂ := (2 + w) / (1 - w)
  change 1 < s.re at hw
  change LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹
  have h := LSeries_one_mul_Lseries_moebius hw
  rw [LSeries_one_eq_riemannZeta hw] at h
  have hn := riemannZeta_ne_zero_of_one_le_re hw.le
  calc
    _ = (riemannZeta s)⁻¹ * (riemannZeta s *
          LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s) := by
            rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    _ = _ := by rw [h, mul_one]

theorem mobiusDiskSum_zero :
    mobiusDiskSum 0 = 6 / (Real.pi : ℂ) ^ 2 := by
  rw [mobiusDiskSum_eq_inv (by norm_num : 1 < (((2 : ℂ) + 0) / (1 - 0)).re)]
  simp only [add_zero, sub_zero, div_one, riemannZeta_two, inv_div]

theorem mobiusDiskSum_first :
    HasDerivAt mobiusDiskSum
      (-3 * deriv riemannZeta 2 / (riemannZeta 2)^2) 0 := by
  let S := fun w : ℂ => (2 + w) / (1 - w)
  have hc : HasDerivAt S 3 0 := by
    have H := ((hasDerivAt_id (0 : ℂ)).const_add 2).div
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ)))
      (by norm_num)
    convert H using 1 <;> norm_num [S, id_def] <;> rfl
  have hS : S 0 = 2 := by norm_num [S]
  have hz : riemannZeta (S 0) ≠ 0 := by
    rw [hS]
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have hd := ((differentiableAt_riemannZeta (show S 0 ≠ 1 by rw [hS]; norm_num)).hasDerivAt.comp
    0 hc).inv hz
  change HasDerivAt (fun w => (riemannZeta (S w))⁻¹)
    (-(deriv riemannZeta (S 0) * 3) / (riemannZeta (S 0))^2) 0 at hd
  rw [hS] at hd
  have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hr : ∀ᶠ w in 𝓝 (0 : ℂ), 1 < (S w).re :=
    hc.continuousAt (ho.mem_nhds (show S 0 ∈ {s : ℂ | 1 < s.re} by
      change 1 < (S 0).re
      rw [hS]
      norm_num))
  have he : mobiusDiskSum =ᶠ[𝓝 (0 : ℂ)] (fun w => (riemannZeta (S w))⁻¹) :=
    hr.mono (fun w hw => mobiusDiskSum_eq_inv hw)
  simpa only [neg_mul, mul_comm (deriv riemannZeta 2) 3] using hd.congr_of_eventuallyEq he

theorem P_of_mobiusDiskSum_extension (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hlocal : g =ᶠ[𝓝 0] mobiusDiskSum) : P := by
  let W := fun s : ℂ => (s - 2) / (s + 1)
  have hden (s : ℂ) (hs : 1 / 2 < s.re) : s + 1 ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hW (s : ℂ) (hs : 1 / 2 < s.re) : DifferentiableAt ℂ W s := by
    have hn := hden s hs
    dsimp only [W]
    fun_prop (disch := assumption)
  have hball (s : ℂ) (hs : 1 / 2 < s.re) : W s ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(s - 2) / (s + 1)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden s hs))]
    by_contra! h
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [Complex.sq_norm, Complex.sq_norm] at hh
    norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] at hh
    nlinarith
  have hinv (s : ℂ) (hs : 1 / 2 < s.re) : (2 + W s) / (1 - W s) = s := by
    have hd := hden s hs
    have hn : 1 - W s ≠ 0 := by
      intro he
      dsimp only [W] at he
      field_simp [hd] at he
      ring_nf at he
      norm_num at he
    apply (div_eq_iff hn).mpr
    dsimp only [W]
    field_simp [hd] <;> ring
  let A := {s : ℂ | 1 < s.re}
  let B := {s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | 0 < s.im}
  let C := {s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s.re < 1}
  let U := (A ∪ B) ∪ C
  have oR (x : ℝ) : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have oI : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
  have oU : IsOpen U := ((oR 1).union ((oR _).inter oI)).union
    ((oR _).inter (isOpen_lt Complex.continuous_re continuous_const))
  have cvR (x : ℝ) : Convex ℝ {s : ℂ | x < s.re} := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have cvI : Convex ℝ {s : ℂ | 0 < s.im} := by
    apply convex_halfSpace_gt (f := Complex.im)
    constructor <;> intros <;> simp
  have cvL : Convex ℝ {s : ℂ | s.re < 1} := by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  have pcA : IsPreconnected A := (cvR 1).isPreconnected
  have pcB : IsPreconnected B := ((cvR _).inter cvI).isPreconnected
  have pcC : IsPreconnected C := ((cvR _).inter cvL).isPreconnected
  have hab : (A ∩ B).Nonempty := ⟨2 + Complex.I, by
    norm_num [A, B, Complex.add_re, Complex.add_im]⟩
  have hbc : ((A ∪ B) ∩ C).Nonempty := by
    refine ⟨3 / 4 + Complex.I, ⟨Or.inr ?_, ?_⟩⟩ <;>
      norm_num [B, C, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
  have pcAB : IsPreconnected (A ∪ B) := by
    obtain ⟨x, hx, hy⟩ := hab
    first
    | exact IsPreconnected.union x hx hy pcA pcB
    | exact pcA.union x hx hy pcB
    | apply IsPreconnected.union x <;> assumption
  have pcU : IsPreconnected U := by
    obtain ⟨x, hx, hy⟩ := hbc
    change IsPreconnected ((A ∪ B) ∪ C)
    first
    | exact IsPreconnected.union x hx hy pcAB pcC
    | exact pcAB.union x hx hy pcC
    | apply IsPreconnected.union x <;> assumption
  have h2 : (2 : ℂ) ∈ A := by norm_num [A]
  let F := fun s : ℂ => g (W s) * riemannZeta s
  have hd : DifferentiableOn ℂ F U := by
    intro s hs
    have hh : 1 / 2 < s.re ∧ s ≠ 1 := by
      rcases hs with (ha | hb) | hc
      · change 1 < s.re at ha
        exact ⟨by linarith, by rintro rfl; norm_num at ha⟩
      · obtain ⟨hl, hi⟩ := hb
        exact ⟨hl, by rintro rfl; norm_num at hi⟩
      · obtain ⟨hl, hu⟩ := hc
        exact ⟨hl, by rintro rfl; norm_num at hu⟩
    exact (((hg _ (hball s hh.1)).differentiableAt.comp s (hW s hh.1)).mul
      (differentiableAt_riemannZeta hh.2)).differentiableWithinAt
  have ht : Tendsto W (𝓝 2) (𝓝 0) := by
    simpa only [W, sub_self, zero_div] using
      (hW 2 (by norm_num)).continuousAt.tendsto
  have he : F =ᶠ[𝓝 2] (fun _ => (1 : ℂ)) := by
    filter_upwards [ht.eventually hlocal, (oR 1).mem_nhds h2] with s he hs
    change 1 < s.re at hs
    change g (W s) = mobiusDiskSum (W s) at he
    have hw := hinv s (by linarith)
    change g (W s) * riemannZeta s = 1
    rw [he, mobiusDiskSum_eq_inv (by rwa [hw]), hw,
      inv_mul_cancel₀ (riemannZeta_ne_zero_of_one_le_re hs.le)]
  have hall := (hd.analyticOnNhd oU).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const pcU (show (2 : ℂ) ∈ U from Or.inl (Or.inl h2)) he
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  have h := hall (show s ∈ U from Or.inr ⟨hl, hu⟩)
  change g (W s) * riemannZeta s = 1 at h
  simp [hz] at h

noncomputable def mobiusSignedTaylor (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k mobiusDiskSum 0

theorem mobiusDiskSum_taylor_germ :
    (fun w : ℂ => ∑' k : ℕ, mobiusSignedTaylor k * w ^ k) =ᶠ[𝓝 0] mobiusDiskSum := by
  let S := fun w : ℂ => (2 + w) / (1 - w)
  have h0 : ContinuousAt S 0 := by
    dsimp only [S]
    fun_prop (disch := norm_num)
  have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), 1 < (S w).re :=
    h0 (ho.mem_nhds (show S 0 ∈ {s : ℂ | 1 < s.re} by
      change 1 < (S 0).re
      norm_num [S]))
  obtain ⟨R, hR, hsub⟩ := Metric.eventually_nhds_iff.mp hev
  have hid : EqOn mobiusDiskSum (fun w => (riemannZeta (S w))⁻¹) (Metric.ball 0 R) :=
    fun w hw => mobiusDiskSum_eq_inv (hsub w hw)
  have hd : DifferentiableOn ℂ (fun w => (riemannZeta (S w))⁻¹) (Metric.ball 0 R) := by
    intro w hw
    have hs := hsub w hw
    have hn : 1 - w ≠ 0 := by
      intro h
      simp [S, h] at hs
    have h1 : S w ≠ 1 := by
      intro h
      rw [h] at hs
      norm_num at hs
    have hS : DifferentiableAt ℂ S w := by
      dsimp only [S]
      fun_prop (disch := assumption)
    exact (((differentiableAt_riemannZeta h1).comp w hS).inv
      (riemannZeta_ne_zero_of_one_le_re hs.le)).differentiableWithinAt
  have hf : DifferentiableOn ℂ mobiusDiskSum (Metric.ball 0 R) := hd.congr hid
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with w hw
  simpa only [mobiusSignedTaylor, sub_zero] using Complex.taylorSeries_eq_on_ball' hw hf

theorem P_of_mobiusSignedTaylor_growth
    (hgrowth : ∀ q : ℝ, 1 < q → ∃ C : ℝ, ∀ k : ℕ, ‖mobiusSignedTaylor k‖ ≤ C * q ^ k) : P := by
  apply P_of_mobiusDiskSum_extension _ ?_ mobiusDiskSum_taylor_germ
  intro w hw
  have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  let r := (1 + ‖w‖) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hwr : ‖w‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  let q := 2 / (1 + r)
  have hd : 0 < 1 + r := by linarith
  have hq : 1 < q := (lt_div_iff₀ hd).mpr (by linarith)
  have hqr : q * r < 1 := by
    rw [show q * r = 2 * r / (1 + r) by dsimp only [q]; ring, div_lt_one hd]
    linarith
  obtain ⟨C, hC⟩ := hgrowth q hq
  have hs := (summable_geometric_of_lt_one
    (mul_nonneg (show 0 ≤ q by linarith) hr.le) hqr).mul_left C
  have hf : DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, mobiusSignedTaylor k * z ^ k)
      (Metric.ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm hs
      (fun k => by fun_prop) Metric.isOpen_ball
    intro k z hz
    have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    calc
      ‖mobiusSignedTaylor k * z ^ k‖ = ‖mobiusSignedTaylor k‖ * ‖z‖ ^ k := by
        rw [norm_mul, norm_pow]
      _ ≤ (C * q ^ k) * r ^ k := mul_le_mul (hC k)
        (pow_le_pow_left₀ (norm_nonneg z) hz'.le k) (pow_nonneg (norm_nonneg z) k)
        ((norm_nonneg _).trans (hC k))
      _ = C * (q * r) ^ k := by rw [mul_pow]; ring
  exact (hf.analyticOnNhd Metric.isOpen_ball) w
    (Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hwr))
```
