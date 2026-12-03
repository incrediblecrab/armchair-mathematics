```lean
theorem coplanar_fiber_compact {S : Set (ℝ × ℝ)} (hS : IsCompact S) (t : ℝ) :
    IsCompact (Prod.mk t ⁻¹' S) := by
  apply (hS.image continuous_snd).of_isClosed_subset
  · exact hS.isClosed.preimage (continuous_const.prodMk continuous_id)
  · intro y hy
    exact ⟨(t, y), hy, rfl⟩

theorem coplanar_fiber_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (t : ℝ) :
    Convex ℝ (Prod.mk t ⁻¹' S) := by
  intro x hx y hy c d hc hd hcd
  have he : c • (t, x) + d • (t, y) = (t, c • x + d • y) := by
    apply Prod.ext
    · change c * t + d * t = t
      rw [← add_mul, hcd, one_mul]
    · rfl
  change (t, c • x + d • y) ∈ S
  rw [← he]
  exact hS hx hy hc hd hcd

theorem coplanar_fiber_interval {S : Set (ℝ × ℝ)} (hk : IsCompact S)
    (hc : Convex ℝ S) {t : ℝ} (ht : t ∈ Prod.fst '' S) :
    ∃ l r : ℝ, l ≤ r ∧ Prod.mk t ⁻¹' S = Icc l r := by
  rcases ht with ⟨⟨t, y⟩, hy, rfl⟩
  have hn : (Prod.mk t ⁻¹' S).Nonempty := ⟨y, hy⟩
  obtain ⟨l, hl⟩ := (coplanar_fiber_compact hk t).exists_isLeast hn
  obtain ⟨r, hr⟩ := (coplanar_fiber_compact hk t).exists_isGreatest hn
  refine ⟨l, r, hl.2 hr.1, Subset.antisymm (fun x hx => ⟨hl.2 hx, hr.2 hx⟩) ?_⟩
  exact (coplanar_fiber_convex hc t).ordConnected.out hl.1 hr.1

theorem coplanar_width_concave {S : Set (ℝ × ℝ)} (hk : IsCompact S)
    (hS : Convex ℝ S) {a b : ℝ} (hproj : Icc a b ⊆ Prod.fst '' S) :
    ConcaveOn ℝ (Icc a b) (fun t => volume.real (Prod.mk t ⁻¹' S)) := by
  refine ⟨convex_Icc a b, ?_⟩
  intro t ht u hu c d hc hd hcd
  let v : ℝ := c • t + d • u
  have hv : v ∈ Icc a b := convex_Icc a b ht hu hc hd hcd
  obtain ⟨l, r, hlr, h₁⟩ := coplanar_fiber_interval hk hS (hproj ht)
  obtain ⟨p, q, hpq, h₂⟩ := coplanar_fiber_interval hk hS (hproj hu)
  obtain ⟨j, k, hjk, h₃⟩ := coplanar_fiber_interval hk hS (hproj hv)
  have mix {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc p q) :
      c • x + d • y ∈ Icc j k := by
    have hx' : x ∈ Prod.mk t ⁻¹' S := h₁.symm ▸ hx
    have hy' : y ∈ Prod.mk u ⁻¹' S := h₂.symm ▸ hy
    rw [← h₃]
    exact hS (show (t, x) ∈ S from hx') (show (u, y) ∈ S from hy') hc hd hcd
  have hL := (mix (show l ∈ Icc l r from ⟨le_rfl, hlr⟩)
    (show p ∈ Icc p q from ⟨le_rfl, hpq⟩)).1
  have hR := (mix (show r ∈ Icc l r from ⟨hlr, le_rfl⟩)
    (show q ∈ Icc p q from ⟨hpq, le_rfl⟩)).2
  change c * volume.real (Prod.mk t ⁻¹' S) + d * volume.real (Prod.mk u ⁻¹' S) ≤
    volume.real (Prod.mk v ⁻¹' S)
  rw [h₁, h₂, h₃]
  simp only [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hpq), ENNReal.toReal_ofReal (sub_nonneg.mpr hjk)]
  simp only [smul_eq_mul] at hL hR
  linarith only [hL, hR]

theorem coplanar_fiber_fubini {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) :
    Integrable (fun t => volume.real (Prod.mk t ⁻¹' S)) ∧
    (∫ t : ℝ, volume.real (Prod.mk t ⁻¹' S)) = volume.real S := by
  classical
  let F : ℝ × ℝ → ℝ := S.indicator 1
  have hf : Integrable F ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact (integrable_indicator_iff hS).2 (integrableOn_const (C := (1 : ℝ)) hfin)
  have e (t : ℝ) : (∫ y : ℝ, F (t, y)) = volume.real (Prod.mk t ⁻¹' S) := by
    have ef : (fun y => F (t, y)) = (Prod.mk t ⁻¹' S).indicator (1 : ℝ → ℝ) := by
      funext y
      by_cases h : (t, y) ∈ S <;> simp [F, Set.indicator, Set.mem_preimage, h]
    rw [ef]
    exact integral_indicator_one (hS.preimage (measurable_const.prodMk measurable_id))
  constructor
  · simpa only [e] using hf.integral_prod_left
  · calc
      _ = ∫ t : ℝ, ∫ y : ℝ, F (t, y) := by simp only [e]
      _ = ∫ z, F z ∂(volume : Measure ℝ).prod volume := (integral_prod F hf).symm
      _ = volume.real S := by
        rw [← Measure.volume_eq_prod ℝ ℝ]
        exact integral_indicator_one hS
```
