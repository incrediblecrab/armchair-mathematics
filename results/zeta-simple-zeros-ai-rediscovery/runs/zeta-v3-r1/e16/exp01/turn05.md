```lean
namespace BoxQuadrature

open Set MeasureTheory

-- This test bounds the whole panel before any division by a sampled value.
theorem chord_tube {f : ℝ → ℂ} {e : ℝ}
    (htube : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f t - (f 0 + (t : ℂ) * (f 1 - f 0))‖ ≤ e)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f t - f 0‖ ≤ ‖f 1 - f 0‖ + e ∧
      ‖f 0‖ - (‖f 1 - f 0‖ + e) ≤ ‖f t‖ := by
  let d := f 1 - f 0
  have hs : ‖(t : ℂ) * d‖ ≤ ‖d‖ := by
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg ht.1] using
      (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d) : t * ‖d‖ ≤ 1 * ‖d‖)
  have he := htube t ht
  change ‖f t - (f 0 + (t : ℂ) * d)‖ ≤ e at he
  have hd : ‖f t - f 0‖ ≤ ‖d‖ + e := by
    calc
      _ = ‖(f t - (f 0 + (t : ℂ) * d)) + (t : ℂ) * d‖ := by congr 1 <;> abel
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add he hs).trans (le_of_eq (add_comm _ _)))
  have hb : ‖f 0‖ ≤ ‖f t - f 0‖ + ‖f t‖ := by
    simpa only [sub_add_cancel, norm_sub_rev (f 0) (f t)] using
      norm_add_le (f 0 - f t) (f t)
  exact ⟨hd, by change ‖f 0‖ - (‖d‖ + e) ≤ ‖f t‖; linarith⟩

private theorem disk_re {z : ℂ} {q : ℝ} (hz : ‖z - 1‖ ≤ q) : 1 - q ≤ z.re := by
  have h := Complex.re_le_norm (1 - z)
  rw [Complex.sub_re, Complex.one_re, norm_sub_rev (1 : ℂ) z] at h
  linarith

private theorem log_deriv_real {v : ℝ → ℂ} {d : ℂ} {x : ℝ}
    (hv : HasDerivAt v d x) (hpos : 0 < (v x).re) :
    HasDerivAt (fun t => Complex.log (v t)) (d / v x) x := by
  have hsl : v x ∈ Complex.slitPlane := Or.inl hpos
  have H := Complex.hasDerivAt_log hsl
  first
  | simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using H.scomp x hv
  | simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (H.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hv

private theorem unit_norm_bound {f : ℝ → ℂ} {C : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ C) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ≤ C := by
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, C :=
      intervalIntegral.integral_mono_on zero_le_one hf.norm intervalIntegrable_const hb
    _ = C := by simp

theorem log_disk_bound {z : ℂ} {q : ℝ} (hz : ‖z - 1‖ ≤ q) (hq : q < 1) :
    ‖Complex.log z‖ ≤ q / (1 - q) := by
  let d := z - 1
  let v (t : ℝ) := 1 + (t : ℂ) * d
  have hv (t : ℝ) : HasDerivAt v d t := by
    have hc : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
      first | exact Complex.ofRealCLM.hasDerivAt | exact Complex.hasDerivAt_ofReal t | exact?
    simpa [v] using (hc.mul_const d).const_add (1 : ℂ)
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t - 1‖ ≤ q := by
    have h := (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)).trans
      (show 1 * ‖d‖ ≤ q by simpa [d] using hz)
    simpa [v, norm_mul, Real.norm_eq_abs, abs_of_nonneg ht.1] using h
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (v t).re :=
    (sub_pos.mpr hq).trans_le (disk_re (hb t ht))
  have hc : ContinuousOn (fun t => d / v t) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    apply continuousOn_const.div (fun t _ => (hv t).continuousAt.continuousWithinAt)
    intro t ht he
    have h := hp t ht
    simpa [he] using h
  have hi := hc.intervalIntegrable (μ := volume)
  have H : (∫ t in (0 : ℝ)..1, d / v t) = Complex.log (v 1) - Complex.log (v 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => log_deriv_real (hv t) (hp t (by simpa [uIcc_of_le zero_le_one] using ht))) hi
  have hv₁ : v 1 = z := by simp [v, d] <;> ring
  have hv₀ : v 0 = 1 := by simp [v]
  rw [hv₁, hv₀, Complex.log_one, sub_zero] at H
  rw [← H]
  apply unit_norm_bound hi
  intro t ht
  rw [norm_div]
  exact (div_le_div_of_nonneg_right hz (norm_nonneg (v t))).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans hz) (sub_pos.mpr hq)
      ((disk_re (hb t ht)).trans (Complex.re_le_norm _)))

-- Unit-speed parameter here means t runs from 0 to 1; dg includes the panel length.
theorem panel_moment_error {f g df dg : ℝ → ℂ} {q G : ℝ}
    (hf₀ : f 0 ≠ 0) (hq : q < 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t / f 0 - 1‖ ≤ q)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (dg t) t)
    (hdf : ContinuousOn df (Icc 0 1)) (hdg : ContinuousOn dg (Icc 0 1))
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ‖dg t‖ ≤ G) :
    ‖(∫ t in (0 : ℝ)..1, g t * (df t / f t)) - g 1 * Complex.log (f 1 / f 0)‖ ≤
      G * (q / (1 - q)) := by
  let v (t : ℝ) := f t / f 0
  let L (t : ℝ) := Complex.log (v t)
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (v t).re :=
    (sub_pos.mpr hq).trans_le (disk_re (hb t ht))
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≠ 0 := by
    intro he
    have h := hp t ht
    simpa [v, he] using h
  have hL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt L (df t / f t) t := by
    have hv : HasDerivAt v (df t / f 0) t := (hf t ht).div_const _
    have H := log_deriv_real hv (hp t ht)
    have he : (df t / f 0) / v t = df t / f t := by
      dsimp [v]
      field_simp [hf₀, hn t ht]
    rwa [he] at H
  let P (t : ℝ) := g t * (df t / f t)
  let Q (t : ℝ) := dg t * L t
  have cP : ContinuousOn P (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (show ContinuousOn g _ from fun t ht => (hg t ht).continuousAt.continuousWithinAt).mul
      (hdf.div (fun t ht => (hf t ht).continuousAt.continuousWithinAt) hn)
  have cQ : ContinuousOn Q (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hdg.mul (fun t ht => (hL t ht).continuousAt.continuousWithinAt)
  have iP := cP.intervalIntegrable (μ := volume)
  have iQ := cQ.intervalIntegrable (μ := volume)
  have H : (∫ t in (0 : ℝ)..1, Q t + P t) = g 1 * L 1 - g 0 * L 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (iQ.add iP)
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (hg t ht).mul (hL t ht)
  rw [intervalIntegral.integral_add iQ iP, show L 0 = 0 by simp [L, v, hf₀],
    mul_zero, sub_zero] at H
  change ‖(∫ t in (0 : ℝ)..1, P t) - g 1 * L 1‖ ≤ _
  rw [← H, show (∫ t in (0 : ℝ)..1, P t) -
    ((∫ t in (0 : ℝ)..1, Q t) + ∫ t in (0 : ℝ)..1, P t) =
    -(∫ t in (0 : ℝ)..1, Q t) by abel, norm_neg]
  apply unit_norm_bound iQ
  intro t ht
  change ‖dg t * L t‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (hG t ht) (log_disk_bound (hb t ht) hq) (norm_nonneg (L t))
    ((norm_nonneg (dg t)).trans (hG t ht))

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end BoxQuadrature
```
