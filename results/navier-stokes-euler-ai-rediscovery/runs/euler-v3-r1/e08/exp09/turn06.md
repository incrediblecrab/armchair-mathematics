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

private theorem box_ae (L H : ℝ) :
    ∀ᵐ y ∂boxMeasure L H, y ∈ Icc 0 L ×ˢ Icc 0 H := by
  unfold boxMeasure
  rw [Measure.prod_restrict]
  apply (ae_restrict_mem (μ := (volume : Measure ℝ).prod volume)
    (measurableSet_Ioc.prod measurableSet_Ioc)).mono
  exact fun y hy => ⟨⟨hy.1.1.le, hy.1.2⟩, ⟨hy.2.1.le, hy.2.2⟩⟩

private theorem slice_FTC {u du : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ r ∈ Icc 0 L, HasDerivAt u (du r) r)
    (hc : ContinuousOn du (Icc 0 L)) :
    (∫ r in Ioc 0 L, du r) = u L - u 0 := by
  rw [← intervalIntegral.integral_of_le hL]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · simpa only [uIcc_of_le hL] using hd
  · apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hL] using hc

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

theorem compact_moment_rate {μ : Measure (ℝ × ℝ)}
    (ic : ∀ b : ℝ, Integrable (fun _ : ℝ × ℝ => b) μ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    {N D : ℝ → ℝ × ℝ → ℝ} (cN : ∀ t, Continuous (N t))
    (cD : Continuous (Function.uncurry D))
    (hd : ∀ t y, y ∈ K → HasDerivAt (fun s => N s y) (D t y) t) (s : ℝ) :
    HasDerivAt (fun t => ∫ y, N t y ∂μ) (∫ y, D s y ∂μ) s := by
  let I := Icc (s - 1) (s + 1)
  have hn : I ∈ nhds s :=
    Icc_mem_nhds (show s - 1 < s by linarith) (show s < s + 1 by linarith)
  have hI : IsCompact I := isCompact_Icc
  obtain ⟨B,hB⟩ := ((hI.prod hK).image cD.norm).bddAbove
  obtain ⟨C,hC⟩ := (hK.image (cN s).norm).bddAbove
  have iN : Integrable (N s) μ := (ic C).mono' (cN s).aestronglyMeasurable
    (hμ.mono (fun y hy => hC ⟨y,hy,rfl⟩))
  have cd : Continuous (D s) := cD.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := N) (F' := D) (bound := fun _ => B) hn
    (Filter.Eventually.of_forall (fun t => (cN t).aestronglyMeasurable)) iN
    cd.aestronglyMeasurable ?_ (ic B) ?_).2
  · exact hμ.mono (fun y hy t ht => hB ⟨(t,y), ⟨ht,hy⟩, rfl⟩)
  · exact hμ.mono (fun y hy t _ => hd t y hy)

-- J and K are the two components of the unweighted current at time s.
-- For an impermeable equator, q(r) = χ(r,0) F(Γ(r,0)) / r³.
theorem cutoff_moment_balance {L H s : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    {χ χR χZ J K JR KZ : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {m mt : ℝ → ℝ × ℝ → ℝ}
    (cχ : Continuous χ) (cχR : Continuous χR) (cχZ : Continuous χZ)
    (cJ : Continuous J) (cK : Continuous K) (cJR : Continuous JR) (cKZ : Continuous KZ)
    (cm : ∀ t, Continuous (m t)) (cmt : Continuous (Function.uncurry mt))
    (dm : ∀ t y, y ∈ Icc 0 L ×ˢ Icc 0 H →
      HasDerivAt (fun u => m u y) (mt t y) t)
    (dχR : ∀ r z, HasDerivAt (fun x => χ (x,z)) (χR (r,z)) r)
    (dχZ : ∀ r z, HasDerivAt (fun x => χ (r,x)) (χZ (r,z)) z)
    (dJ : ∀ r z, HasDerivAt (fun x => J (x,z)) (JR (r,z)) r)
    (dK : ∀ r z, HasDerivAt (fun x => K (r,x)) (KZ (r,z)) z)
    (law : ∀ y ∈ Icc 0 L ×ˢ Icc 0 H, mt s y + JR y + KZ y = 0)
    (sides : ∀ z ∈ Icc 0 H, χ (L,z) * J (L,z) = χ (0,z) * J (0,z))
    (top : ∀ r ∈ Icc 0 L, χ (r,H) * K (r,H) = 0)
    (bottom : ∀ r ∈ Icc 0 L, χ (r,0) * K (r,0) = -q r) :
    HasDerivAt (fun t => ∫ y, χ y * m t y ∂boxMeasure L H)
      ((∫ y, χR y * J y + χZ y * K y ∂boxMeasure L H) - ∫ r in 0..L, q r) s := by
  let X := fun y => χR y * J y + χ y * JR y
  let Y := fun y => χZ y * K y + χ y * KZ y
  let A := fun y => χR y * J y + χZ y * K y
  have cx : Continuous X := (cχR.mul cJ).add (cχ.mul cJR)
  have cy : Continuous Y := (cχZ.mul cK).add (cχ.mul cKZ)
  have ca : Continuous A := (cχR.mul cJ).add (cχZ.mul cK)
  have hdiv := cutoff_divergence hL hH
    (P := fun y => χ y * J y) (Q := fun y => χ y * K y)
    cx.continuousOn cy.continuousOn
    (fun r _ z _ => (dχR r z).mul (dJ r z))
    (fun r _ z _ => (dχZ r z).mul (dK r z)) sides top
  have hb : (∫ r in 0..L, χ (r,0) * K (r,0)) = ∫ r in 0..L, -q r :=
    intervalIntegral.integral_congr (fun r hr => bottom r (by simpa only [uIcc_of_le hL] using hr))
  rw [hb, intervalIntegral.integral_neg, neg_neg] at hdiv
  have hid : (∫ y, χ y * mt s y ∂boxMeasure L H) =
      (∫ y, A y ∂boxMeasure L H) - ∫ r in 0..L, q r := calc
    _ = ∫ y, A y - (X y + Y y) ∂boxMeasure L H := by
      apply integral_congr_ae
      filter_upwards [box_ae L H] with y hy
      dsimp only [A, X, Y]
      linear_combination χ y * law y hy
    _ = _ := by
      rw [integral_sub (integrable_box ca.continuousOn)
        (integrable_box (cx.add cy).continuousOn), hdiv]
  have ht := compact_moment_rate (μ := boxMeasure L H)
    (N := fun t y => χ y * m t y) (D := fun t y => χ y * mt t y)
    (fun _ => integrable_box continuousOn_const) (isCompact_Icc.prod isCompact_Icc)
    (box_ae L H) (fun t => cχ.mul (cm t)) ((cχ.comp continuous_snd).mul cmt)
    (fun t y hy => (dm t y hy).const_mul (χ y)) s
  rw [hid] at ht
  exact ht

theorem cap_contrast {η dη U : ℝ → ℝ} {H A : ℝ}
    (hη : ∀ z ∈ uIcc 0 H, HasDerivAt η (dη z) z)
    (iη : IntervalIntegrable dη volume 0 H)
    (iU : IntervalIntegrable (fun z => (-dη z) * U z) volume 0 H)
    (h0 : η 0 = 1) (hH : η H = 0) :
    A - (∫ z in 0..H, (-dη z) * U z) =
      ∫ z in 0..H, (-dη z) * (A - U z) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hη iη
  rw [hH, h0, zero_sub] at he
  calc
    _ = (∫ z in 0..H, (-dη z) * A) - ∫ z in 0..H, (-dη z) * U z := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, he]
      ring
    _ = ∫ z in 0..H, ((-dη z) * A - (-dη z) * U z) :=
      (intervalIntegral.integral_sub (iη.neg.mul_const A) iU).symm
    _ = _ := intervalIntegral.integral_congr (fun z _ => (mul_sub _ _ _).symm)

end ShrinkingSwirl
```
