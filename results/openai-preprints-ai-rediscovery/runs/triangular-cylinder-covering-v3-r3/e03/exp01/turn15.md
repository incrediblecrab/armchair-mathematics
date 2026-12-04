```lean
lemma fan_length_from_chords {E F : Set ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hc : IsCompact E)
    (hw : ∀ a ∈ E, ∀ b ∈ E, a ≤ b →
      ∃ s t : ℝ, Icc s t ⊆ F ∧ k*(b-a) ≤ t-s) :
    ENNReal.ofReal k * volume E ≤ volume F := by
  rcases E.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨a,ha⟩ : ∃ a, IsLeast E a := hc.exists_isLeast h
  obtain ⟨b,hb⟩ : ∃ b, IsGreatest E b := hc.exists_isGreatest h
  obtain ⟨s,t,hF,hwidth⟩ := hw a ha.1 b hb.1 (ha.2 hb.1)
  have hE : E ⊆ Icc a b := fun x hx => ⟨ha.2 hx,hb.2 hx⟩
  calc
    _ ≤ ENNReal.ofReal k * volume (Icc a b) := by
      gcongr
      exact measure_mono hE
    _ = ENNReal.ofReal (k*(b-a)) := by
      rw [Real.volume_Icc, ENNReal.ofReal_mul hk]
    _ ≤ ENNReal.ofReal (t-s) := ENNReal.ofReal_le_ofReal hwidth
    _ = volume (Icc s t) := Real.volume_Icc.symm
    _ ≤ _ := measure_mono hF

lemma fan_area_from_chords {E F : Set (ℝ × ℝ)} {k : ℝ} (hk : 0 ≤ k)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hc : ∀ h : ℝ, IsCompact (Prod.mk h ⁻¹' E))
    (hw : ∀ h a : ℝ, (h,a) ∈ E → ∀ b : ℝ, (h,b) ∈ E → a ≤ b →
      ∃ s t : ℝ, Icc s t ⊆ Prod.mk h ⁻¹' F ∧ k*(b-a) ≤ t-s) :
    ENNReal.ofReal k * (volume.prod volume) E ≤ (volume.prod volume) F := by
  rw [Measure.prod_apply hE, Measure.prod_apply hF]
  calc
    _ = ∫⁻ h : ℝ, ENNReal.ofReal k * volume (Prod.mk h ⁻¹' E) :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := lintegral_mono fun h =>
      fan_length_from_chords hk (hc h) (hw h)

-- This is the coordinate change from fan_medial_fiber to the chord
-- hypothesis of fan_area_from_chords. At one fixed height the whole lift
-- of the segment has coordinates a + t*w + d*v, 0 ≤ t ≤ L.
lemma fan_chart_segment {a b w v : Fin 4 → ℝ} {L D r s e f : ℝ}
    (hL : 0 ≤ L) (hb : ∀ k, b k = a k + L*w k + D*v k)
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hlo : ∀ k, 0 ≤ (1-r)*a k+r*b k-e*v k)
    (hhi : ∀ k, 0 ≤ (1-s)*a k+s*b k+f*v k)
    (hcost : ∑ k, max (b k-a k+(-D)*v k) 0 ≤ e+f+(r-s)*(-D)) :
    ∃ d₀ d₁ : ℝ,
      Icc d₀ d₁ ⊆ {d | ∃ t ∈ Icc (0 : ℝ) L, ∀ k, 0 ≤ a k+t*w k+d*v k} ∧
      (∑ k, max (w k) 0)*L ≤ d₁-d₀ := by
  let d₀ := r*D-e
  let d₁ := s*D+f
  have H₀ (k) : 0 ≤ a k+(r*L)*w k+d₀*v k := by
    have H := hlo k
    rw [hb k] at H
    dsimp [d₀]
    linarith only [H]
  have H₁ (k) : 0 ≤ a k+(s*L)*w k+d₁*v k := by
    have H := hhi k
    rw [hb k] at H
    dsimp [d₁]
    linarith only [H]
  have W (k) : max (b k-a k+(-D)*v k) 0 = max (w k) 0 * L := by
    rw [hb k, show a k+L*w k+D*v k-a k+(-D)*v k = L*w k by ring]
    by_cases hw : 0 ≤ w k
    · rw [max_eq_left hw, max_eq_left (mul_nonneg hL hw), mul_comm]
    · have h := le_of_not_ge hw
      rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hL h), zero_mul]
  simp_rw [W] at hcost
  rw [← Finset.sum_mul] at hcost
  refine ⟨d₀,d₁,?_,by dsimp [d₀,d₁]; linarith only [hcost]⟩
  intro d hd
  rcases eq_or_lt_of_le (hd.1.trans hd.2) with heq | hlt
  · have hd₀ : d = d₀ := le_antisymm (heq ▸ hd.2) hd.1
    exact ⟨r*L,⟨mul_nonneg hr.1 hL,by nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) hL]⟩,
      hd₀ ▸ H₀⟩
  let u := (d-d₀)/(d₁-d₀)
  have hpos := sub_pos.mpr hlt
  have hu₀ : 0 ≤ u := div_nonneg (sub_nonneg.mpr hd.1) hpos.le
  have hu₁ : u ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hd.2 _)
  have hmix : d = (1-u)*d₀+u*d₁ := by
    have h : u*(d₁-d₀) = d-d₀ := div_mul_cancel₀ _ hpos.ne'
    linarith only [h]
  let t := (1-u)*(r*L)+u*(s*L)
  refine ⟨t,⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hu₁) (mul_nonneg hr.1 hL))
    (mul_nonneg hu₀ (mul_nonneg hs.1 hL)),?_⟩,?_⟩
  · dsimp [t]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu₁) (mul_nonneg (sub_nonneg.mpr hr.2) hL),
      mul_nonneg hu₀ (mul_nonneg (sub_nonneg.mpr hs.2) hL)]
  · intro k
    rw [hmix]
    dsimp only [t]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu₁) (H₀ k),mul_nonneg hu₀ (H₁ k)]
```
