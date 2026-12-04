```lean
open Set Metric Filter
open scoped Topology

set_option maxHeartbeats 2000000 in
private theorem reciprocal_defect_diverges_at_boundary_zero
    {X : ℂ → ℂ} {p : ℂ} (hr : 0 < ‖p‖)
    (hX : DifferentiableOn ℂ X (ball 0 ‖p‖))
    (hfree : ∀ z : ℂ, ‖z‖ < ‖p‖ → X z ≠ 0)
    (hp : ContinuousAt X p) (hpz : X p = 0)
    (hpos : ContinuousAt X (↑‖p‖ : ℂ)) (hreal : X (↑‖p‖ : ℂ) ≠ 0) :
    ¬ Summable (fun n : ℕ =>
      let b := (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z : ℂ => (X z)⁻¹) 0
      (‖b‖ - b.re) * ‖p‖ ^ n) := by
  let r := ‖p‖
  let G := fun z : ℂ => (X z)⁻¹
  let b := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 0
  let d := fun n : ℕ => ‖b n‖ - (b n).re
  have hd (n : ℕ) : 0 ≤ d n := sub_nonneg.mpr (Complex.re_le_norm _)
  change ¬ Summable (fun n : ℕ => d n * r ^ n)
  intro hsum
  let D := ∑' n : ℕ, d n * r ^ n
  have hlt {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : ‖z‖ < r := by
    simpa only [dist_zero_right] using mem_ball.mp hz
  have hG : DifferentiableOn ℂ G (ball 0 r) :=
    hX.inv (fun z hz => hfree z (hlt hz))
  have htay (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      HasSum (fun n : ℕ => b n * z ^ n) (G z) := by
    have he : ∑' n : ℕ, b n * (z - 0) ^ n = G z :=
      Complex.taylorSeries_eq_on_ball' hz hG
    rw [sub_zero] at he
    have hsumm : Summable (fun n : ℕ => b n * z ^ n) := by
      by_contra hns
      rw [tsum_eq_zero_of_not_summable hns] at he
      exact (inv_ne_zero (hfree z (hlt hz))) he.symm
    rw [← he]
    exact hsumm.hasSum
  have hterm (a z : ℂ) (n : ℕ) :
      ‖a * z ^ n‖ = (a * (↑‖z‖ : ℂ) ^ n).re + (‖a‖ - a.re) * ‖z‖ ^ n := by
    rw [norm_mul, norm_pow, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hmajor (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      ‖G z‖ ≤ (G (↑‖z‖ : ℂ)).re + D := by
    have hy : (↑‖z‖ : ℂ) ∈ ball (0 : ℂ) r := by
      simpa [mem_ball, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] using hlt hz
    have hpart (N : ℕ) : ‖∑ n ∈ Finset.range N, b n * z ^ n‖ ≤
        (∑ n ∈ Finset.range N, b n * (↑‖z‖ : ℂ) ^ n).re + D := by
      have hbnd : ∑ n ∈ Finset.range N, d n * ‖z‖ ^ n ≤ D := calc
        _ ≤ ∑ n ∈ Finset.range N, d n * r ^ n :=
          Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hlt hz).le n) (hd n))
        _ ≤ D := hsum.sum_le_tsum _ (fun n _ => mul_nonneg (hd n) (pow_nonneg hr.le n))
      calc
        _ ≤ ∑ n ∈ Finset.range N, ‖b n * z ^ n‖ := norm_sum_le _ _
        _ = (∑ n ∈ Finset.range N, b n * (↑‖z‖ : ℂ) ^ n).re +
              ∑ n ∈ Finset.range N, d n * ‖z‖ ^ n := by
          rw [Complex.re_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun n _ => hterm (b n) z n)
        _ ≤ _ := add_le_add le_rfl hbnd
    have H₁ : Tendsto (fun N : ℕ => ‖∑ n ∈ Finset.range N, b n * z ^ n‖)
        atTop (𝓝 ‖G z‖) := (htay z hz).tendsto_sum_nat.norm
    have H₂ : Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.range N, b n * (↑‖z‖ : ℂ) ^ n).re + D)
        atTop (𝓝 ((G (↑‖z‖ : ℂ)).re + D)) :=
      ((Complex.continuous_re.continuousAt.tendsto.comp
        (htay _ hy).tendsto_sum_nat).add tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto H₁ H₂ (Eventually.of_forall hpart)
  have hprod (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      1 ≤ ‖X z‖ * ((G (↑‖z‖ : ℂ)).re + D) := calc
    1 = ‖X z‖ * ‖G z‖ := by
      rw [show G z = (X z)⁻¹ from rfl, norm_inv,
        mul_inv_cancel₀ (norm_pos_iff.mpr (hfree z (hlt hz))).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmajor z hz) (norm_nonneg _)
  have hcG : ContinuousAt G (↑‖p‖ : ℂ) := hpos.inv₀ hreal
  have hrad : ContinuousAt (fun z : ℂ => (↑‖z‖ : ℂ)) p :=
    (Complex.continuous_ofReal.comp continuous_norm).continuousAt
  have hc : ContinuousAt (fun z : ℂ => G (↑‖z‖ : ℂ)) p :=
    hcG.tendsto.comp hrad.tendsto
  let F := fun z : ℂ => ‖X z‖ * ((G (↑‖z‖ : ℂ)).re + D)
  have H : ContinuousAt F p :=
    hp.norm.mul ((Complex.continuous_re.continuousAt.comp hc).add continuousAt_const)
  have hpcl : p ∈ closure (ball (0 : ℂ) r) := by
    rw [closure_ball (0 : ℂ) hr.ne']
    exact mem_closedBall.mpr (by simp)
  haveI : (𝓝[ball (0 : ℂ) r] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hpcl
  have H' : Tendsto F (𝓝[ball (0 : ℂ) r] p) (𝓝 (F p)) :=
    H.tendsto.mono_left nhdsWithin_le_nhds
  have hend : 1 ≤ F p := by
    apply ge_of_tendsto H'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hprod z hz
  norm_num [F, hpz] at hend

set_option maxHeartbeats 2000000 in
theorem notP_forces_reciprocal_defect_at_first_zero (hn : ¬ P) :
    ∃ p : ℂ, 0 < ‖p‖ ∧ ‖p‖ < 1 ∧ liXiPull p = 0 ∧
      (∀ z : ℂ, ‖z‖ < ‖p‖ → liXiPull z ≠ 0) ∧
      ¬ Summable (fun n : ℕ =>
        let b := (n.factorial : ℂ)⁻¹ *
          iteratedDeriv n (fun z : ℂ => (liXiPull z)⁻¹) 0
        (‖b‖ - b.re) * ‖p‖ ^ n) := by
  let X := liXiPull
  have hX {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ X z := by
    have he : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hc : DifferentiableAt ℂ (fun v : ℂ => (1 - v)⁻¹) z := by
      fun_prop (disch := assumption)
    exact (cayleyFilledXi_entire ((1 - z)⁻¹)).comp z hc
  have hX0 : X 0 = 1 := by simp [X, liXiPull]
  obtain ⟨s, hslo, hshi, hsz⟩ := counterexample_in_right_strip.mp hn
  have hs : s ≠ 0 := by rintro rfl; norm_num at hslo
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hshi
  let w := 1 - s⁻¹
  have hw : ‖w‖ < 1 := by
    rw [show w = (s - 1) / s by dsimp [w]; field_simp [hs],
      norm_div, div_lt_one (norm_pos_iff.mpr hs)]
    by_contra! hle
    have hh := pow_le_pow_left₀ (norm_nonneg s) hle 2
    rw [Complex.sq_norm, Complex.sq_norm] at hh
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero] at hh
    nlinarith
  have hwz : X w = 0 := by
    change cayleyFilledXi ((1 - w)⁻¹) = 0
    rw [show (1 - w)⁻¹ = s by simp [w]]
    exact (cayleyFilledXi_eq_zero_iff hslo hs1).mpr hsz
  let K : Set ℂ := closedBall 0 ‖w‖
  have hK (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ ‖w‖ := by
    simpa only [dist_zero_right] using mem_closedBall.mp hz
  have hK1 (z : ℂ) (hz : z ∈ K) : z ≠ 1 := by
    rintro rfl
    simpa using (hK 1 hz).trans_lt hw
  letI : CompactSpace K := by
    first
    | exact isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) ‖w‖)
    | dsimp [K]; infer_instance
  let A : Set K := {z | X (z : ℂ) = 0}
  have hcont : Continuous (fun z : K => X (z : ℂ)) :=
    continuous_iff_continuousAt.mpr (fun z =>
      (hX (hK1 z z.property)).continuousAt.comp continuous_subtype_val.continuousAt)
  have hAc : IsClosed A := isClosed_eq hcont continuous_const
  have hAn : A.Nonempty := ⟨⟨w, mem_closedBall.mpr (by simp)⟩, hwz⟩
  obtain ⟨p, hpA, hmin⟩ := hAc.isCompact.exists_isMinOn hAn
    (f := fun z : K => ‖(z : ℂ)‖) (continuous_norm.comp continuous_subtype_val).continuousOn
  let r := ‖(p : ℂ)‖
  have hpz : X (p : ℂ) = 0 := hpA
  have hr : 0 < r := by
    apply norm_pos_iff.mpr
    intro he
    rw [he, hX0] at hpz
    exact one_ne_zero hpz
  have hrw : r ≤ ‖w‖ := hK p p.property
  have hr1 : r < 1 := hrw.trans_lt hw
  have hfree (z : ℂ) (hz : ‖z‖ < r) : X z ≠ 0 := by
    intro he
    let t : K := ⟨z, mem_closedBall.mpr (by simpa using hz.le.trans hrw)⟩
    have ht : t ∈ A := he
    apply (not_le_of_gt hz)
    first
    | exact hmin ht
    | exact hmin t ht
    | exact (isMinOn_iff.mp hmin) t ht
    | exact (isMinOn_iff.mp hmin) ht
  have hreal : X (r : ℂ) ≠ 0 := by
    let t : ℂ := ↑((1 - r)⁻¹)
    have ht : 1 < t.re := by
      change 1 < (1 - r)⁻¹
      rw [← one_div, lt_div_iff₀ (sub_pos.mpr hr1)]
      linarith
    have ht1 : t ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at ht
      exact lt_irrefl _ ht
    change cayleyFilledXi ((1 - (r : ℂ))⁻¹) ≠ 0
    rw [show (1 - (r : ℂ))⁻¹ = t by simp [t]]
    intro he
    exact riemannZeta_ne_zero_of_one_le_re ht.le
      ((cayleyFilledXi_eq_zero_iff (s := t) (by linarith) ht1).mp he)
  have hrne : (r : ℂ) ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.ofReal_re, Complex.one_re] at hh
    linarith
  have hball : DifferentiableOn ℂ X (ball (0 : ℂ) r) := by
    intro z hz
    have hz' : ‖z‖ < r := by simpa only [dist_zero_right] using mem_ball.mp hz
    have hzK : z ∈ K := mem_closedBall.mpr (by simpa using hz'.le.trans hrw)
    exact (hX (hK1 z hzK)).differentiableWithinAt
  exact ⟨(p : ℂ), hr, hr1, hpz, hfree,
    reciprocal_defect_diverges_at_boundary_zero (X := X) (p := (p : ℂ)) hr hball
      hfree (hX (hK1 p p.property)).continuousAt hpz (hX hrne).continuousAt hreal⟩
```
