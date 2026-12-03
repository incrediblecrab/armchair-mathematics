```lean
theorem slitPlane_of_pos_mul_re {v q : ℂ} (hv : 0 ≤ v.re) (h : 0 < (v * q).re) :
    q ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : q.im = 0
  · left
    rw [Complex.mul_re, hi, mul_zero, sub_zero] at h
    exact pos_of_mul_pos_right h hv
  · exact Or.inr hi

theorem homotopy_ratio_slit_near_zero {f : ℂ → ℂ} {p : ℂ} {m : ℕ} {u : ℝ}
    (hf : AnalyticAt ℂ f p) (hu : 0 < u) (hm : analyticOrderAt f p = ↑(m + 1)) :
    ∀ᶠ w in nhds p, p.re ≤ w.re → w ≠ p →
      1 + (u : ℂ) * (deriv f w / f w) ∈ slitPlane := by
  obtain ⟨g, hg, hgp, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  have he : f =ᶠ[nhds p] (fun w => (w - p) ^ (m + 1) * g w) := by
    change ∀ᶠ w in nhds p, f w = (w - p) ^ (m + 1) * g w
    simpa only [smul_eq_mul] using hfg
  let K (w : ℂ) := (w - p) * (1 + (u : ℂ) * (deriv g w / g w)) + (u : ℂ) * (m + 1)
  have hc : ContinuousAt K p := by
    dsimp [K]
    exact ((continuousAt_id.sub continuousAt_const).mul
      (continuousAt_const.add (continuousAt_const.mul
        (hg.deriv.continuousAt.div hg.continuousAt hgp)))).add continuousAt_const
  have hk : 0 < (K p).re := by
    simp [K, Complex.mul_re]
    positivity
  have hpos : ∀ᶠ w in nhds p, 0 < (K w).re :=
    (Complex.continuous_re.continuousAt.comp hc).eventually (lt_mem_nhds hk)
  filter_upwards [he, he.deriv, hg.eventually_analyticAt, hg.continuousAt.eventually_ne hgp,
    hpos] with w hw hd hg' hgw hp
  intro hre hne
  have hv : w - p ≠ 0 := sub_ne_zero.mpr hne
  have he_pow : (fun z : ℂ => z - p) ^ (m + 1) = (fun z : ℂ => (z - p) ^ (m + 1)) := by
    funext z
    simp
  have hpow : HasDerivAt (fun z : ℂ => (z - p) ^ (m + 1))
      (((m + 1 : ℕ) : ℂ) * (w - p)^m) w := by
    rw [← he_pow]
    simpa using (((hasDerivAt_id w).sub_const p).pow (m + 1))
  have hdw := (hpow.mul hg'.differentiableAt.hasDerivAt).deriv
  apply slitPlane_of_pos_mul_re (v := w - p) (by simpa using sub_nonneg.mpr hre)
  have hreg : (w - p) * (1 + (u : ℂ) * (deriv f w / f w)) = K w := by
    rw [hw, hd]
    change (w - p) * (1 + (u : ℂ) *
      (deriv ((fun z : ℂ => (z - p)^(m + 1)) * g) w / _)) = _
    rw [hdw]
    dsimp [K]
    push_cast
    rw [pow_succ]
    field_simp [hv, hgw] <;> ring
  rwa [hreg]

theorem vertical_log_flux {Q : ℂ → ℂ} {x b t : ℝ}
    (ha : ∀ y ∈ uIcc b t, AnalyticAt ℂ Q ((x : ℂ) + (y : ℂ) * I))
    (hs : ∀ y ∈ uIcc b t, Q ((x : ℂ) + (y : ℂ) * I) ∈ slitPlane) :
    (∫ y in b..t, (logDeriv Q ((x : ℂ) + (y : ℂ) * I)).re) =
      (Q ((x : ℂ) + (t : ℂ) * I)).arg - (Q ((x : ℂ) + (b : ℂ) * I)).arg := by
  let w (z : ℂ) := (x : ℂ) + z * I
  have hw (z : ℂ) : HasDerivAt w I z := by
    simpa [w] using (((hasDerivAt_id z).mul_const I).const_add (x : ℂ))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y hy
    have H := ((((Complex.hasDerivAt_log (hs y hy)).comp _ (ha y hy).differentiableAt.hasDerivAt).comp
      (y : ℂ) (hw y)).const_mul (-I)).real_of_complex
    simpa [Function.comp_def, w, Complex.log_im, logDeriv, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using H
  · apply ContinuousOn.intervalIntegrable
    intro y hy
    have hn : Q (w y) ≠ 0 := by
      intro hz
      have hh := Complex.mem_slitPlane_iff.mp (hs y hy)
      change 0 < (Q (w y)).re ∨ (Q (w y)).im ≠ 0 at hh
      simp [hz] at hh
    have hd : ContinuousAt (fun z => deriv Q z / Q z) (w y) :=
      (ha y hy).deriv.continuousAt.div (ha y hy).continuousAt hn
    have hw' : ContinuousAt (fun v : ℝ => w (v : ℂ)) y :=
      (hw y).continuousAt.comp Complex.continuous_ofReal.continuousAt
    have H := Complex.continuous_re.continuousAt.tendsto.comp (hd.tendsto.comp hw'.tendsto)
    exact (show ContinuousAt (fun v : ℝ => (deriv Q (w v) / Q (w v)).re) y from H).continuousWithinAt
```
