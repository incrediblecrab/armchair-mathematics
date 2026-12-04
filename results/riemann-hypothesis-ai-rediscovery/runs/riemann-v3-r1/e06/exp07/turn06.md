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
    first | exact pcA.union hab pcB | exact pcA.union pcB hab
  have pcU : IsPreconnected U := by
    first | exact pcAB.union hbc pcC | exact pcAB.union pcC hbc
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
```
