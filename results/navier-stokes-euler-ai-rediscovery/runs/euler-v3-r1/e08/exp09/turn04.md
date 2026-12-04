```lean
namespace ShrinkingSwirl

noncomputable abbrev boxMeasure (L H : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 H))

theorem integrable_box {L H : ℝ} {w : ℝ × ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 L ×ˢ Icc 0 H)) :
    Integrable w (boxMeasure L H) := by
  unfold boxMeasure
  rw [Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
    (isCompact_Icc.prod isCompact_Icc) hw).mono_set
      (fun y hy => ⟨⟨hy.1.1.le, hy.1.2⟩, ⟨hy.2.1.le, hy.2.2⟩⟩)

private theorem slice_FTC {u du : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ r ∈ Icc 0 L, HasDerivAt u (du r) r)
    (hc : ContinuousOn du (Icc 0 L)) :
    (∫ r in Ioc 0 L, du r) = u L - u 0 := by
  rw [← intervalIntegral.integral_of_le hL]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · simpa only [uIcc_of_le hL] using hd
  · apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hL] using hc

-- P and Q are the radial and vertical components of the cutoff current.
theorem cutoff_divergence {L H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    {P Q X Y : ℝ × ℝ → ℝ}
    (cx : ContinuousOn X (Icc 0 L ×ˢ Icc 0 H))
    (cy : ContinuousOn Y (Icc 0 L ×ˢ Icc 0 H))
    (dx : ∀ r ∈ Icc 0 L, ∀ z ∈ Icc 0 H,
      HasDerivAt (fun q => P (q,z)) (X (r,z)) r)
    (dy : ∀ r ∈ Icc 0 L, ∀ z ∈ Icc 0 H,
      HasDerivAt (fun q => Q (r,q)) (Y (r,z)) z)
    (sides : ∀ z ∈ Icc 0 H, P (L,z) = P (0,z))
    (top : ∀ r ∈ Icc 0 L, Q (r,H) = 0) :
    (∫ y, X y + Y y ∂boxMeasure L H) = -(∫ r in 0..L, Q (r,0)) := by
  have ix := integrable_box cx
  have iy := integrable_box cy
  have sx (z : ℝ) (hz : z ∈ Icc 0 H) : (∫ r in Ioc 0 L, X (r,z)) = 0 := by
    have hc : ContinuousOn (fun r => X (r,z)) (Icc 0 L) :=
      cx.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,hz⟩)
    rw [slice_FTC hL (fun r hr => dx r hr z hz) hc, sides z hz, sub_self]
  have sy (r : ℝ) (hr : r ∈ Icc 0 L) :
      (∫ z in Ioc 0 H, Y (r,z)) = -Q (r,0) := by
    have hc : ContinuousOn (fun z => Y (r,z)) (Icc 0 H) :=
      cy.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hr,hz⟩)
    rw [slice_FTC hH (fun z hz => dy r hr z hz) hc, top r hr, zero_sub]
  have ex : (∫ y, X y ∂boxMeasure L H) = 0 := calc
    _ = ∫ r in Ioc 0 L, ∫ z in Ioc 0 H, X (r,z) := integral_prod _ ix
    _ = ∫ z in Ioc 0 H, ∫ r in Ioc 0 L, X (r,z) :=
      integral_integral_swap (f := fun r z => X (r,z)) ix
    _ = ∫ _z in Ioc 0 H, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc (fun z hz => sx z ⟨hz.1.le,hz.2⟩)
    _ = 0 := by simp
  rw [integral_add ix iy, ex, zero_add]
  calc
    _ = ∫ r in Ioc 0 L, ∫ z in Ioc 0 H, Y (r,z) := integral_prod _ iy
    _ = ∫ r in Ioc 0 L, -Q (r,0) :=
      setIntegral_congr_fun measurableSet_Ioc (fun r hr => sy r ⟨hr.1.le,hr.2⟩)
    _ = _ := by rw [intervalIntegral.integral_of_le hL, integral_neg]

end ShrinkingSwirl
```
