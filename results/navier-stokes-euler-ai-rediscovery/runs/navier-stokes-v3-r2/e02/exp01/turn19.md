```lean
private theorem tail_increment {y dy q : ℝ → ℝ} {T s b θ : ℝ}
    (hTs : T ≤ s) (hsb : s ≤ b)
    (hy : ContinuousOn y (Icc s b))
    (hder : ∀ a ∈ Ioo s b, HasDerivAt y (dy a) a)
    (hi : IntervalIntegrable dy volume s b)
    (hq : IntegrableOn q (Ioi T)) (hq₀ : ∀ x ∈ Ioi T, 0 ≤ q x)
    (hdiff : ∀ a ∈ Ioo s b, y a < θ → dy a ≤ q a)
    (hlo : ∀ a ∈ Ioo s b, y a < θ) :
    y b - y s ≤ ∫ x in Ioi T, q x := by
  have hsub : Ioc s b ⊆ Ioi T := fun _ ha => hTs.trans_lt ha.1
  have hqi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hsb).mpr (hq.mono_set hsub)
  have heq : Ioo s b =ᵐ[volume] Icc s b := Ioo_ae_eq_Icc
  have hmem : ∀ᵐ x ∂volume.restrict (Icc s b), x ∈ Ioo s b := by
    rw [← Measure.restrict_congr_set heq]
    exact ae_restrict_mem measurableSet_Ioo
  have hle : dy ≤ᵐ[volume.restrict (Icc s b)] q := by
    filter_upwards [hmem] with x hx using hdiff x hx (hlo x hx)
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi T)] q := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))]
      with x hx using hq₀ x hx
  calc
    y b - y s = ∫ x in s..b, dy x :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsb hy hder hi).symm
    _ ≤ ∫ x in s..b, q x := intervalIntegral.integral_mono_ae_restrict hsb hi hqi hle
    _ = ∫ x in Ioc s b, q x := intervalIntegral.integral_of_le hsb
    _ ≤ ∫ x in Ioi T, q x :=
      setIntegral_mono_set hq hnon (Filter.Eventually.of_forall fun x hx => hsub hx)

private theorem no_threshold_crossing {y : ℝ → ℝ} {s t θ Q : ℝ}
    (hst : s ≤ t) (hgap : y s + Q < θ) (hy : ContinuousOn y (Icc s t))
    (hinc : ∀ b ∈ Icc s t, (∀ a ∈ Ioo s b, y a < θ) → y b - y s ≤ Q) :
    y t < θ := by
  by_contra! ht
  let A := Icc s t ∩ y ⁻¹' Ici θ
  have hclosed : IsClosed A := hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hc : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed (fun _ hx => hx.1)
  have hne : A.Nonempty := ⟨t, ⟨hst, le_rfl⟩, ht⟩
  obtain ⟨b, hb, hmin⟩ := hc.exists_isLeast hne
  have hb₁ : b ∈ Icc s t := hb.1
  have hb₂ : θ ≤ y b := hb.2
  have hlow (a : ℝ) (ha : a ∈ Ioo s b) : y a < θ := by
    by_contra! h
    have haA : a ∈ A := ⟨⟨ha.1.le, ha.2.le.trans hb₁.2⟩, h⟩
    exact ha.2.not_ge (hmin haA)
  linarith [hinc b hb₁ hlow]

private theorem lifespan_budget_of_threshold_crossings
    {y dy q : ℝ → ℝ} {T R θ Q D : ℝ}
    (hT : 0 ≤ T) (hD₀ : 0 ≤ D) (hgap : Q < θ)
    (hy₀ : ∀ x, 0 ≤ y x) (hy : ContinuousOn y (Ico T R))
    (hder : ∀ a ∈ Ioo T R, HasDerivAt y (dy a) a)
    (hi : ∀ s b : ℝ, T ≤ s → s ≤ b → b < R → IntervalIntegrable dy volume s b)
    (hq : IntegrableOn q (Ioi T)) (hq₀ : ∀ x ∈ Ioi T, 0 ≤ q x)
    (htail : (∫ x in Ioi T, q x) ≤ Q)
    (hdiff : ∀ a ∈ Ioo T R, y a < θ → dy a ≤ q a)
    (hdiss : ∀ b ∈ Ico T R, IntervalIntegrable y volume 0 b ∧
      (∫ x in (0 : ℝ)..b, y x) ≤ D)
    (hcross : ∀ s ∈ Ico T R, ∃ t ∈ Ico s R, θ ≤ y t) :
    (∀ s ∈ Ico T R, θ - Q ≤ y s) ∧ R ≤ T + D / (θ - Q) := by
  have lower (s : ℝ) (hs : s ∈ Ico T R) : θ - Q ≤ y s := by
    by_contra! h
    obtain ⟨t, ht, hhit⟩ := hcross s hs
    have hc : ContinuousOn y (Icc s t) :=
      hy.mono fun a ha => ⟨hs.1.trans ha.1, ha.2.trans_lt ht.2⟩
    apply (not_lt_of_ge hhit)
    apply no_threshold_crossing ht.1 (by linarith : y s + Q < θ) hc
    intro b hb hlo
    have hbR := hb.2.trans_lt ht.2
    have sub (a : ℝ) (ha : a ∈ Ioo s b) : a ∈ Ioo T R :=
      ⟨hs.1.trans_lt ha.1, ha.2.trans hbR⟩
    exact (tail_increment hs.1 hb.1
      (hy.mono fun a ha => ⟨hs.1.trans ha.1, ha.2.trans_lt hbR⟩)
      (fun a ha => hder a (sub a ha)) (hi s b hs.1 hb.1 hbR) hq hq₀
      (fun a ha => hdiff a (sub a ha)) hlo).trans htail
  refine ⟨lower, ?_⟩
  let L := T + D / (θ - Q)
  have hp := sub_pos.mpr hgap
  have hTL : T ≤ L := le_add_of_nonneg_right (div_nonneg hD₀ hp.le)
  by_contra! h
  have hLR : L < R := h
  let b := (L + R) / 2
  have hLb : L < b := by dsimp [b]; linarith
  have hb : b ∈ Ico T R := ⟨hTL.trans hLb.le, by dsimp [b]; linarith⟩
  have hc : ContinuousOn y (Icc T b) :=
    hy.mono fun a ha => ⟨ha.1, ha.2.trans_lt hb.2⟩
  have hiy : IntervalIntegrable y volume T b :=
    (show ContinuousOn y (uIcc T b) by rwa [uIcc_of_le hb.1]).intervalIntegrable
  have hmin := intervalIntegral.integral_mono_on hb.1
    (intervalIntegrable_const (c := θ - Q)) hiy
    (fun a ha => lower a ⟨ha.1, ha.2.trans_lt hb.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmin
  have hmono := intervalIntegral.integral_mono_interval hT hb.1 (le_refl b)
    (Filter.Eventually.of_forall hy₀) (hdiss b hb).1
  have hsmall : b - T ≤ D / (θ - Q) :=
    (le_div_iff₀ hp).mpr (hmin.trans (hmono.trans (hdiss b hb).2))
  dsimp only [L] at hLb
  linarith
```
