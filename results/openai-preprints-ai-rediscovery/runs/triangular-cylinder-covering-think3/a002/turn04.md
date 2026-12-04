```lean
private def medianStrip (l r : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc l r ∧ z.2 ∈ Icc (f z.1) (g z.1)}

private theorem medianStrip_volume (l r A B : ℝ) (f g : ℝ → ℝ)
    (hlr : l ≤ r) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x ∈ Icc l r, f x ≤ g x)
    (hlin : ∀ x, g x - f x = A*x+B) :
    volume (medianStrip l r f g) =
      ENNReal.ofReal ((r-l)*(A*(l+r)/2+B)) := by
  have hm : MeasurableSet (medianStrip l r f g) :=
    (measurable_fst measurableSet_Icc).inter
      ((measurableSet_le (hf.measurable.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hg.measurable.comp measurable_fst)))
  have hsec (x : ℝ) :
      volume (Prod.mk x ⁻¹' medianStrip l r f g) =
        (Icc l r).indicator (fun t => ENNReal.ofReal (g t - f t)) x := by
    by_cases hx : x ∈ Icc l r
    · have he : Prod.mk x ⁻¹' medianStrip l r f g = Icc (f x) (g x) := by
        ext y
        change (x ∈ Icc l r ∧ y ∈ Icc (f x) (g x)) ↔ y ∈ Icc (f x) (g x)
        exact ⟨fun h => h.2, fun hy => ⟨hx, hy⟩⟩
      rw [he, Real.volume_Icc, indicator_of_mem hx]
    · have he : Prod.mk x ⁻¹' medianStrip l r f g = ∅ := by
        ext y
        change (x ∈ Icc l r ∧ y ∈ Icc (f x) (g x)) ↔ False
        exact ⟨fun h => hx h.1, False.elim⟩
      simp [he, hx]
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply hm]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc]
  calc
    _ = ENNReal.ofReal (∫ x in Icc l r, g x - f x) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact (hg.sub hf).continuousOn.integrableOn_Icc
      · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
            (measurableSet_Icc : MeasurableSet (Icc l r))] with x hx
        exact sub_nonneg.mpr (hfg x hx)
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
      simp_rw [hlin]
      congr 1
      calc
        (∫ x in l..r, A*x+B) = ∫ x in l..r, A*x^1+B := by simp
        _ = _ := by
          simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
            [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
             intervalIntegral.integral_const, smul_eq_mul, integral_pow]
          norm_num <;> ring

def medianChartShadow (a b : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ s t w : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ w ∧ s+t+w ≤ 1 ∧
    z.1 = a*s+(1-a)*t ∧ z.2 = b*s+(1-b)*t+w}

private theorem medianChartShadow_small {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    volume (medianChartShadow a b) ≤ ENNReal.ofReal (1/2 : ℝ) := by
  let R := medianStrip 0 a (fun _ => 0) (fun _ => 1)
  have hR : volume R = ENNReal.ofReal a := by
    simpa [R] using medianStrip_volume 0 a 0 1 (fun _ => 0) (fun _ => 1)
      ha continuous_const continuous_const (by intros; norm_num) (by intros; ring)
  have hD : 0 ≤ 1-2*a := by linarith
  have hb₁ : 0 ≤ 1-b := by linarith
  have ha₁ : 0 ≤ 1-a := by linarith
  have bounds (z : ℝ × ℝ) (hz : z ∈ medianChartShadow a b) :
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ z.1 ∧ z.1 ≤ a+(1-2*a)*t ∧
        (1-b)*t ≤ z.2 ∧ b*t ≤ 1-z.2 := by
    obtain ⟨s,t,w,hs,ht,hw,hsum,hx,hy⟩ := hz
    refine ⟨t, ht, by linarith, ?_, ?_, ?_, ?_⟩
    · rw [hx]
      positivity
    · nlinarith only [hx, mul_nonneg ha (show 0 ≤ 1-s-t by linarith)]
    · nlinarith only [hy, mul_nonneg hb hs, hw]
    · nlinarith only [hy, hsum, mul_nonneg hb₁ hs]
  by_cases hd : 1-2*a = 0
  · have H : medianChartShadow a b ⊆ R := by
      intro z hz
      obtain ⟨t,ht,_,hx,hx',hy,hy'⟩ := bounds z hz
      rw [hd, zero_mul, add_zero] at hx'
      exact ⟨⟨hx,hx'⟩, (mul_nonneg hb₁ ht).trans hy, by linarith [mul_nonneg hb ht]⟩
    exact (measure_mono H).trans (hR.le.trans (ENNReal.ofReal_le_ofReal ha'))
  have hpos : 0 < 1-2*a := lt_of_le_of_ne hD (Ne.symm hd)
  let v (x : ℝ) := (x-a)/(1-2*a)
  let T := medianStrip a (1-a) (fun x => (1-b)*v x) (fun x => 1-b*v x)
  have hT : volume T = ENNReal.ofReal ((1-2*a)/2) := by
    have H := medianStrip_volume a (1-a) (-1/(1-2*a)) (1+a/(1-2*a))
      (fun x => (1-b)*v x) (fun x => 1-b*v x) (by linarith)
      (by dsimp [v]; fun_prop) (by dsimp [v]; fun_prop)
      (by
        intro x hx
        have h : v x ≤ 1 := (div_le_one hpos).mpr (by linarith [hx.2])
        linarith)
      (by intro x; dsimp [v]; ring)
    change volume (medianStrip _ _ _ _) = _
    rw [H]
    apply congrArg ENNReal.ofReal
    calc
      _ = (1-2*a) + (a-1/2)*((1-2*a)*(1-2*a)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hd]; ring
  have H : medianChartShadow a b ⊆ R ∪ T := by
    intro z hz
    obtain ⟨t,ht,ht',hx,hx',hy,hy'⟩ := bounds z hz
    by_cases hc : z.1 ≤ a
    · exact Or.inl ⟨⟨hx,hc⟩, (mul_nonneg hb₁ ht).trans hy, by linarith [mul_nonneg hb ht]⟩
    · have hv : v z.1 ≤ t := (div_le_iff₀ hpos).mpr (by linarith only [hx', mul_comm t (1-2*a)])
      refine Or.inr ⟨⟨le_of_not_ge hc, ?_⟩,
        (mul_le_mul_of_nonneg_left hv hb₁).trans hy, ?_⟩
      · nlinarith only [hx', mul_nonneg hD (sub_nonneg.mpr ht')]
      · linarith [mul_le_mul_of_nonneg_left hv hb]
  calc
    _ ≤ volume (R ∪ T) := measure_mono H
    _ ≤ volume R + volume T := measure_union_le _ _
    _ = _ := by
      have hhalf : 0 ≤ (1-2*a)/2 := by linarith
      rw [hR, hT, ← ENNReal.ofReal_add ha hhalf]
      congr 1
      ring

theorem medianChartShadow_volume_le {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    volume (medianChartShadow a b) ≤ ENNReal.ofReal (1/2 : ℝ) := by
  by_cases h : a ≤ 1/2
  · exact medianChartShadow_small ha.1 h hb.1 hb.2
  have H : medianChartShadow a b ⊆ medianChartShadow (1-a) (1-b) := by
    rintro z ⟨s,t,w,hs,ht,hw,hsum,hx,hy⟩
    exact ⟨t,s,w,ht,hs,hw,by linarith,by linarith only [hx],by linarith only [hy]⟩
  exact (measure_mono H).trans (medianChartShadow_small (sub_nonneg.mpr ha.2)
    (by linarith) (sub_nonneg.mpr hb.2) (by linarith [hb.1]))

/-- On the median section `s = t` all the charts agree. Its area is at
least half the area of each chart's full shadow. -/
theorem medianChart_measurable_relative_price {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ i, a i ∈ Icc 0 1) (hb : ∀ i, b i ∈ Icc 0 1)
    (B : Fin m → Set (ℝ × ℝ)) (hfin : ∀ i, volume (B i) ≠ ⊤)
    (hcover : ∀ s t w : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ w → s+t+w ≤ 1 →
      ∃ i, (a i*s+(1-a i)*t, b i*s+(1-b i)*t+w) ∈ B i) :
    1/2 ≤ ∑ i, (volume (B i)).toReal /
      (volume (medianChartShadow (a i) (b i))).toReal := by
  let S := medianStrip 0 (1/2) id (fun x => 1-x)
  have hS : volume S = ENNReal.ofReal (1/4 : ℝ) := by
    have H := medianStrip_volume 0 (1/2) (-2) 1 id (fun x => 1-x) (by norm_num)
      continuous_id (by fun_prop)
      (by intro x hx; change x ≤ 1-x; linarith [hx.2])
      (by intro x; change 1-x-x = -2*x+1; ring)
    convert H using 1 <;> norm_num
  have params {z : ℝ × ℝ} (hz : z ∈ S) :
      0 ≤ z.1 ∧ 0 ≤ z.2-z.1 ∧ z.1+z.1+(z.2-z.1) ≤ 1 := by
    obtain ⟨⟨hx,_⟩,hl,hr⟩ := hz
    change z.1 ≤ z.2 at hl
    change z.2 ≤ 1-z.1 at hr
    exact ⟨hx, sub_nonneg.mpr hl, by linarith⟩
  have hsub : S ⊆ ⋃ i, B i := by
    intro z hz
    obtain ⟨hx,hw,hs⟩ := params hz
    obtain ⟨i,hi⟩ := hcover _ _ _ hx hx hw hs
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    convert hi using 1 <;> ext <;> dsimp <;> ring
  have hsum : (1/4 : ℝ) ≤ ∑ i, (volume (B i)).toReal := by
    have H := (measure_mono hsub).trans (measure_iUnion_le (μ := volume) B)
    rw [tsum_fintype, hS] at H
    have he : ENNReal.ofReal (∑ i, (volume (B i)).toReal) = ∑ i, volume (B i) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hfin i)
    rw [← he] at H
    have HH := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    rwa [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)] at HH
  have price (i : Fin m) : 2*(volume (B i)).toReal ≤ (volume (B i)).toReal /
      (volume (medianChartShadow (a i) (b i))).toReal := by
    have H : S ⊆ medianChartShadow (a i) (b i) := by
      intro z hz
      obtain ⟨hx,hw,hs⟩ := params hz
      exact ⟨z.1,z.1,z.2-z.1,hx,hx,hw,hs,by ring,by ring⟩
    have hl : volume S ≤ volume (medianChartShadow (a i) (b i)) := measure_mono H
    rw [hS] at hl
    have hu := medianChartShadow_volume_le (ha i) (hb i)
    have h₀ := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu) hl
    have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/4)] at h₀
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/2)] at h₁
    apply (le_div_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) h₀)).mpr
    have hB : 0 ≤ (volume (B i)).toReal := ENNReal.toReal_nonneg
    nlinarith only [mul_nonneg hB (sub_nonneg.mpr h₁)]
  have HP := Finset.sum_le_sum (s := Finset.univ) fun i _ => price i
  rw [← Finset.mul_sum] at HP
  linarith only [hsum, HP]
```
