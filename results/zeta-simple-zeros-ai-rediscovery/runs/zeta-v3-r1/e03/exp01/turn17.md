```lean
theorem slitPlane_of_pos_mul_re {v q : ℂ} (hv : 0 ≤ v.re) (h : 0 < (v * q).re) :
    q ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : q.im = 0
  · left
    rw [Complex.mul_re, hi, mul_zero, sub_zero] at h
    exact pos_of_mul_pos_right h hv
  · exact Or.inr hi

-- Even at a multiple zero, a small rightward shift of the line avoids the
-- branch cut of the quotient. Its regularized residue is the positive u(m+1).
theorem homotopy_ratio_slit_near_zero {f : ℂ → ℂ} {p : ℂ} {m : ℕ} {u : ℝ}
    (hf : AnalyticAt ℂ f p) (hu : 0 < u) (hm : analyticOrderAt f p = ↑(m + 1)) :
    ∀ᶠ w in nhds p, p.re ≤ w.re → w ≠ p →
      1 + (u : ℂ) * (deriv f w / f w) ∈ slitPlane := by
  obtain ⟨g, hg, hgp, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  have he : f =ᶠ[nhds p] (fun w => (w - p) ^ (m + 1) * g w) := by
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
  have hpow : HasDerivAt (fun z : ℂ => (z - p) ^ (m + 1))
      (((m + 1 : ℕ) : ℂ) * (w - p)^m) w := by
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
```
