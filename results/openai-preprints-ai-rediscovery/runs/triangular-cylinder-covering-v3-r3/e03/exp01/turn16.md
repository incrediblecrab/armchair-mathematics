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
    _ ≤ ENNReal.ofReal k * volume (Icc a b) := by gcongr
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

-- v is the common seam velocity. The slide hypothesis is precisely
-- fan_medial_fiber for v = p-q. Q need only have interval sections.
lemma fan_cell_chart_area {v w : Fin 4 → ℝ} {o : ℝ → Fin 4 → ℝ}
    {Q : ℝ → Set ℝ} (hv : ∑ k, v k = 0) (hw : ∑ k, w k = 0)
    (ho : ∀ h, ∑ k, o h k = 1)
    (hQ : ∀ h x, x ∈ Q h → ∀ y ∈ Q h, Icc x y ⊆ Q h)
    (slide : ∀ a b : Fin 4 → ℝ, (∀ k, a k ∈ Icc (0 : ℝ) (1/2)) →
      (∀ k, b k ∈ Icc (0 : ℝ) (1/2)) → ∑ k, a k = 1 → ∀ c : ℝ,
      ∃ r ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ∃ e ≥ 0, ∃ f ≥ 0,
        (∀ k, 0 ≤ (1-r)*a k+r*b k-e*v k) ∧
        (∀ k, 0 ≤ (1-s)*a k+s*b k+f*v k) ∧
        ∑ k, max (b k-a k+c*v k) 0 ≤ e+f+(r-s)*c) :
    let E : Set (ℝ × ℝ) := {u | u.2 ∈ Q u.1 ∧ ∃ d : ℝ,
      ∀ k, o u.1 k+u.2*w k+d*v k ∈ Icc (0 : ℝ) (1/2)}
    let F : Set (ℝ × ℝ) := {u | ∃ t ∈ Q u.1, ∀ k, 0 ≤ o u.1 k+t*w k+u.2*v k}
    MeasurableSet E → MeasurableSet F → (∀ h : ℝ, IsCompact (Prod.mk h ⁻¹' E)) →
      ENNReal.ofReal (∑ k, max (w k) 0) * (volume.prod volume) E ≤ (volume.prod volume) F := by
  dsimp only
  intro hE hF hc
  apply fan_area_from_chords (Finset.sum_nonneg (fun k _ => le_max_right (w k) 0)) hE hF hc
  intro h x hx y hy hxy
  obtain ⟨hxQ,A,hA⟩ := hx
  obtain ⟨hyQ,B,hB⟩ := hy
  let a := fun k => o h k+x*w k+A*v k
  let b := fun k => o h k+y*w k+B*v k
  have hsa : ∑ k, a k = 1 := by
    simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, hw, hv, ho, mul_zero, add_zero]
  obtain ⟨r,hr,s,hs,e,_,f,_,hl,hu,hcost⟩ := slide a b hA hB hsa (-(B-A))
  have hb (k) : b k = a k+(y-x)*w k+(B-A)*v k := by dsimp [a,b]; ring
  obtain ⟨d₀,d₁,hseg,hwidth⟩ := fan_chart_segment (sub_nonneg.mpr hxy) hb hr hs hl hu hcost
  refine ⟨A+d₀,A+d₁,?_,by linarith only [hwidth]⟩
  intro d hd
  have hdd : d-A ∈ Icc d₀ d₁ := ⟨by linarith only [hd.1],by linarith only [hd.2]⟩
  obtain ⟨t,ht,htet⟩ := hseg hdd
  refine ⟨x+t,hQ h x hxQ y hyQ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩,?_⟩
  intro k
  have H := htet k
  change 0 ≤ o h k+(x+t)*w k+d*v k
  dsimp only [a] at H
  linarith only [H]
```
