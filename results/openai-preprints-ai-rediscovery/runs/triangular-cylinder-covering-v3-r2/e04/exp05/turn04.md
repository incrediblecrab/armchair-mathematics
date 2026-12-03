```lean
open scoped NNReal ENNReal Topology

theorem incident_lipschitz_area (L : ℝ≥0) (f : Space → Space)
    (hf : LipschitzWith L f) (B : Set Space) :
    Measure.euclideanHausdorffMeasure 2 (f '' B) ≤
      (L : ℝ≥0∞)^2 * Measure.euclideanHausdorffMeasure 2 B := by
  have h : Measure.hausdorffMeasure (2 : ℝ) (f '' B) ≤
      (L : ℝ≥0∞)^2 * Measure.hausdorffMeasure (2 : ℝ) B := by
    simpa using hf.hausdorffMeasure_image_le (d := (2 : ℝ)) (by norm_num) B
  unfold Measure.euclideanHausdorffMeasure
  simp only [smul_apply]
  trace_state
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h (zero_le _)
    _ = _ := by ac_rfl

theorem incident_project_carrier (c : Cylinder) {x : Space} (hx : x ∈ c.carrier) :
    projection c.axis x ∈ c.base := by
  obtain ⟨b, hb, a, rfl⟩ := hx
  simpa [projection, inner_add_right, real_inner_smul_right, c.perpendicular b hb,
    real_inner_self_eq_norm_sq, c.unit_axis] using hb

theorem incident_project_copy (u o x : Space) (s : ℝ) :
    projection u (o + s • x) = projection u o + s • projection u x := by
  simp only [projection, inner_add_right, real_inner_smul_right, add_smul, mul_smul,
    smul_sub]
  abel

theorem incident_shadow_pullback (K : Set Space) (c : Cylinder) (o : Space)
    {s : ℝ} (hs : s ≠ 0) (h : ∀ x ∈ K, o + s • x ∈ c.carrier) :
    projection c.axis '' K ⊆
      (fun y : Space => s⁻¹ • (y - projection c.axis o)) '' c.base := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨projection c.axis (o + s • x), incident_project_carrier c (h x hx), ?_⟩
  simp [incident_project_copy, smul_smul, hs]

theorem incident_inverse_lip (s : ℝ) (o : Space) :
    LipschitzWith ‖s⁻¹‖₊ (fun y : Space => s⁻¹ • (y - o)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (s⁻¹ • (x - o)) (s⁻¹ • (y - o)) ≤ (‖s⁻¹‖₊ : ℝ) * dist x y
  rw [dist_eq_norm, ← smul_sub, show x - o - (y - o) = x - y by abel,
    norm_smul, dist_eq_norm]
  exact le_rfl

theorem incident_copy_price (K : Set Space) (c : Cylinder) (o : Space)
    {s : ℝ} (hs : 0 < s) (h : ∀ x ∈ K, o + s • x ∈ c.carrier) :
    s^2 * minShadowArea K ≤ area c.base := by
  let L : ℝ≥0 := ‖s⁻¹‖₊
  have hle : Measure.euclideanHausdorffMeasure 2 (projection c.axis '' K) ≤
      (L : ℝ≥0∞)^2 * Measure.euclideanHausdorffMeasure 2 c.base :=
    (measure_mono (incident_shadow_pullback K c o hs.ne' h)).trans
      (incident_lipschitz_area L _ (incident_inverse_lip s (projection c.axis o)) c.base)
  have htop : (L : ℝ≥0∞)^2 * Measure.euclideanHausdorffMeasure 2 c.base ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) c.finite_area
  have hreal := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top htop hle) htop).mpr hle
  have hLn : (L : ℝ≥0∞).toReal = s⁻¹ := by
    simp [L, Real.norm_eq_abs, abs_of_pos hs]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, hLn] at hreal
  have hreal' : shadowArea K c.axis ≤ (s⁻¹)^2 * area c.base := hreal
  have hmin : minShadowArea K ≤ shadowArea K c.axis := by
    apply csInf_le _ (show ∃ u : Space, ‖u‖ = 1 ∧ shadowArea K c.axis = shadowArea K u from
      ⟨c.axis, c.unit_axis, rfl⟩)
    exact ⟨0, by rintro a ⟨u, hu, rfl⟩; exact ENNReal.toReal_nonneg⟩
  calc
    s^2 * minShadowArea K ≤ s^2 * ((s⁻¹)^2 * area c.base) :=
      mul_le_mul_of_nonneg_left (hmin.trans hreal') (sq_nonneg s)
    _ = area c.base := by field_simp [hs.ne']

theorem incident_chart_price (D : Set (Fin 3 → ℝ)) (o : Space)
    (A : (Fin 3 → ℝ) →ₗ[ℝ] Space) (c : Cylinder) (q : Fin 3 → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ p ∈ D, o + A (q + s • p) ∈ c.carrier) :
    s^2 * minShadowArea ((fun p => o + A p) '' D) ≤ area c.base := by
  rcases hs.eq_or_lt with hz | hp
  · rw [← hz]
    simpa using (ENNReal.toReal_nonneg : 0 ≤ area c.base)
  apply incident_copy_price _ c (o + A q - s • o) hp
  rintro _ ⟨p, hD, rfl⟩
  have he : o + A q - s • o + s • (o + A p) = o + A (q + s • p) := by
    simp only [map_add, map_smul, smul_add]
    abel
  rw [he]
  exact h p hD

theorem incident_price_endpoint {M b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : ∀ s : ℝ, 0 < s → s < r → s^2 * M ≤ b) : r^2 * M ≤ b := by
  rcases hr.eq_or_lt with hz | hp
  · simpa [← hz] using hb
  · have hc : Continuous (fun s : ℝ => s^2 * M) := by fun_prop
    have ht : Filter.Tendsto (fun s : ℝ => s^2 * M) (𝓝[<] r) (𝓝 (r^2 * M)) :=
      (hc.tendsto r).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin (s := Iio r) (a := r),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with s hsr hs
    exact h s hs hsr
```
