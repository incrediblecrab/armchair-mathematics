```lean
private theorem small_time_of_dissipation {y : ℝ → ℝ} {T D θ : ℝ}
    (hT : 0 < T) (hy₀ : ∀ x, 0 ≤ y x)
    (hy : IntervalIntegrable y volume 0 (2 * T))
    (hD : (∫ x in (0 : ℝ)..(2 * T), y x) ≤ D) (hsmall : D / T < θ / 2) :
    ∃ s ∈ Icc T (2 * T), y s < θ / 2 := by
  have h₂ : T ≤ 2 * T := by linarith
  have h₀₂ : 0 ≤ 2 * T := hT.le.trans h₂
  have hy' : IntervalIntegrable y volume T (2 * T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h₂]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₀₂).mp hy).mono_set
      (fun x hx => ⟨hT.le.trans_lt hx.1, hx.2⟩)
  by_contra hn
  have hlo (x : ℝ) (hx : x ∈ Icc T (2 * T)) : θ / 2 ≤ y x :=
    le_of_not_gt (fun h => hn ⟨x, hx, h⟩)
  have hc := intervalIntegral.integral_mono_on h₂
    (intervalIntegrable_const (c := θ / 2)) hy' hlo
  rw [intervalIntegral.integral_const, smul_eq_mul] at hc
  have hm := intervalIntegral.integral_mono_interval hT.le h₂ (le_refl (2 * T))
    (Filter.Eventually.of_forall hy₀) hy
  nlinarith [hc.trans (hm.trans hD), (div_lt_iff₀ hT).mp hsmall]

private theorem barrier_of_integrated_bound {y : ℝ → ℝ} {s t θ B : ℝ}
    (hst : s ≤ t) (hs : y s < θ / 2) (hB : B < θ / 2)
    (hy : ContinuousOn y (Icc s t))
    (hinc : ∀ b ∈ Icc s t, (∀ a ∈ Ioo s b, y a < θ) → y b - y s ≤ B) :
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

private theorem enstrophy_increment {y dy q : ℝ → ℝ} {T s b θ : ℝ}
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

private theorem late_enstrophy_control {y dy q : ℝ → ℝ} {T R D θ : ℝ}
    (hT : 0 < T) (hR : 2 * T < R)
    (hy₀ : ∀ x, 0 ≤ y x) (hyi : IntervalIntegrable y volume 0 (2 * T))
    (hD : (∫ x in (0 : ℝ)..(2 * T), y x) ≤ D) (havg : D / T < θ / 2)
    (hy : ContinuousOn y (Ico T R))
    (hd : ∀ a ∈ Ioo T R, HasDerivAt y (dy a) a)
    (hdi : ∀ s b : ℝ, T ≤ s → s ≤ b → b < R → IntervalIntegrable dy volume s b)
    (hq : IntegrableOn q (Ioi T)) (hq₀ : ∀ x ∈ Ioi T, 0 ≤ q x)
    (htail : (∫ x in Ioi T, q x) < θ / 2)
    (hdiff : ∀ a ∈ Ioo T R, y a < θ → dy a ≤ q a) :
    ∃ s ∈ Icc T (2 * T), y s < θ / 2 ∧
      ∀ t ∈ Ico s R, y t ≤ y s + (∫ x in Ioi T, q x) := by
  obtain ⟨s, hs, hsθ⟩ := small_time_of_dissipation hT hy₀ hyi hD havg
  refine ⟨s, hs, hsθ, ?_⟩
  have inc (b : ℝ) (hsb : s ≤ b) (hb : b < R) (hlo : ∀ a ∈ Ioo s b, y a < θ) :
      y b - y s ≤ ∫ x in Ioi T, q x := by
    have sub (a : ℝ) (ha : a ∈ Ioo s b) : a ∈ Ioo T R :=
      ⟨hs.1.trans_lt ha.1, ha.2.trans hb⟩
    exact enstrophy_increment hs.1 hsb
      (hy.mono fun a ha => ⟨hs.1.trans ha.1, ha.2.trans_lt hb⟩)
      (fun a ha => hd a (sub a ha)) (hdi s b hs.1 hsb hb) hq hq₀
      (fun a ha => hdiff a (sub a ha)) hlo
  have no_cross (t : ℝ) (ht : t ∈ Ico s R) : y t < θ :=
    barrier_of_integrated_bound ht.1 hsθ htail
      (hy.mono fun a ha => ⟨hs.1.trans ha.1, ha.2.trans_lt ht.2⟩)
      (fun b hb => inc b hb.1 (hb.2.trans_lt ht.2))
  intro t ht
  have h := inc t ht.1 ht.2 (fun a ha => no_cross a ⟨ha.1.le, ha.2.trans ht.2⟩)
  linarith
```
