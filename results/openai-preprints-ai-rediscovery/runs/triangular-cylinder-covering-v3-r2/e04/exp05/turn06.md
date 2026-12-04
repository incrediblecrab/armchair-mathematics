```lean
open scoped NNReal ENNReal Topology

noncomputable def incidentRepairRadius (t : Fin 3 → ℝ) : ℝ :=
  max 0 (min (t 0) (min (t 1) (min (t 2) (((∑ i, t i) - 1) / 2))))

theorem incidentRepair_sum_branch (a b c r : ℝ)
    (h : (a + b + c - 1) / 2 ≤ r) :
    4/7 ≤ (1-a)^2 + (1-b)^2 + (1-c)^2 + r^2 := by
  nlinarith only [h, sq_nonneg (1-a-2/7), sq_nonneg (1-b-2/7),
    sq_nonneg (1-c-2/7), sq_nonneg (r-4/7)]

theorem incidentRepair_price (t : Fin 3 → ℝ) :
    (1/2 : ℝ) ≤ (∑ i, (1 - t i)^2) + (incidentRepairRadius t)^2 := by
  let r := incidentRepairRadius t
  let d := ((∑ i, t i) - 1) / 2
  have h : min (t 0) (min (t 1) (min (t 2) d)) ≤ r := le_max_right _ _
  have splitMin (a b : ℝ) (hab : min a b ≤ r) : a ≤ r ∨ b ≤ r := by
    rcases le_total a b with h' | h'
    · exact Or.inl ((min_eq_left h') ▸ hab)
    · exact Or.inr ((min_eq_right h') ▸ hab)
  have coord (a : ℝ) (ha : a ≤ r) : 1/2 ≤ (1-a)^2 + r^2 := by
    nlinarith only [ha, sq_nonneg (1-a-1/2), sq_nonneg (r-1/2)]
  change (1/2 : ℝ) ≤ (∑ i, (1 - t i)^2) + r^2
  rw [Fin.sum_univ_three]
  rcases splitMin _ _ h with h₀ | h₁₂
  · linarith only [coord _ h₀, sq_nonneg (1-t 1), sq_nonneg (1-t 2)]
  rcases splitMin _ _ h₁₂ with h₁ | h₂d
  · linarith only [coord _ h₁, sq_nonneg (1-t 0), sq_nonneg (1-t 2)]
  rcases splitMin _ _ h₂d with h₂ | hd
  · linarith only [coord _ h₂, sq_nonneg (1-t 0), sq_nonneg (1-t 1)]
  · have hd' : (t 0 + t 1 + t 2 - 1) / 2 ≤ r := by
      simpa only [d, Fin.sum_univ_three] using hd
    linarith only [incidentRepair_sum_branch _ _ _ _ hd']

theorem incidentRepair_allocation (t : Fin 3 → ℝ)
    (ht : ∀ i, t i ≤ 1) (hp : 0 < incidentRepairRadius t) :
    ∃ w : Fin 3 → ℝ,
      (∀ i, 0 ≤ w i ∧ w i ≤ t i - incidentRepairRadius t) ∧
      ∑ i, w i = 1 - incidentRepairRadius t := by
  let d := ((∑ i, t i) - 1) / 2
  let r := min (t 0) (min (t 1) (min (t 2) d))
  have hr : 0 < r := by
    by_contra! hn
    have hz : incidentRepairRadius t = 0 := max_eq_left hn
    linarith only [hp, hz]
  have he : incidentRepairRadius t = r := max_eq_right hr.le
  rw [he]
  have h₀ : r ≤ t 0 := min_le_left _ _
  have h' : r ≤ min (t 1) (min (t 2) d) := min_le_right _ _
  have h₁ := h'.trans (min_le_left _ _)
  have h'' := h'.trans (min_le_right _ _)
  have h₂ := h''.trans (min_le_left _ _)
  have hd : r ≤ (t 0 + t 1 + t 2 - 1) / 2 := by
    simpa only [d, Fin.sum_univ_three] using h''.trans (min_le_right _ _)
  let b := min (t 1 - r) (1 - t 0)
  have hb : 0 ≤ b := le_min (sub_nonneg.mpr h₁) (sub_nonneg.mpr (ht 0))
  refine ⟨![t 0 - r, b, 1 - t 0 - b], ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ t 0 - r ∧ t 0 - r ≤ t 0 - r
      exact ⟨sub_nonneg.mpr h₀, le_rfl⟩
    · change 0 ≤ b ∧ b ≤ t 1 - r
      exact ⟨hb, min_le_left _ _⟩
    · change 0 ≤ 1 - t 0 - b ∧ 1 - t 0 - b ≤ t 2 - r
      refine ⟨sub_nonneg.mpr (min_le_right _ _), ?_⟩
      dsimp only [b]
      rcases le_total (t 1 - r) (1 - t 0) with h | h
      · rw [min_eq_left h]
        linarith only [hd]
      · rw [min_eq_right h]
        linarith only [h₂]
  · rw [Fin.sum_univ_three]
    change t 0 - r + b + (1 - t 0 - b) = 1 - r
    ring

def incidentSimplex : Set (Fin 3 → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ (∑ j, p j) ≤ 1}

noncomputable def incidentScore (p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1 - (∑ j, p j) + p i

theorem incidentRepair_closed_copy (t : Fin 3 → ℝ) (ht : ∀ i, t i ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) (hsr : s < incidentRepairRadius t) :
    ∃ q : Fin 3 → ℝ, ∀ p ∈ incidentSimplex,
      q + s • p ∈ incidentSimplex ∧ ∀ i, incidentScore (q + s • p) i < t i := by
  let r := incidentRepairRadius t
  obtain ⟨w, hw, hwSum⟩ := incidentRepair_allocation t ht (hs.trans_lt hsr)
  let q : Fin 3 → ℝ := fun i => w i + (r - s) / 3
  have hq : ∑ j, q j = 1 - s := by
    dsimp only [q]
    rw [Finset.sum_add_distrib, hwSum]
    simp [r] <;> ring
  refine ⟨q, ?_⟩
  intro p hp
  have hp₀ := hp.1
  have hp₁ := hp.2
  have hsum : ∑ j, (q + s • p) j = 1 - s + s * ∑ j, p j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq]
  constructor
  · refine ⟨fun i => ?_, ?_⟩
    · change 0 ≤ w i + (r - s) / 3 + s * p i
      exact add_nonneg (add_nonneg (hw i).1 (div_nonneg (sub_nonneg.mpr hsr.le)
        (by norm_num))) (mul_nonneg hs (hp₀ i))
    · rw [hsum]
      linarith only [mul_le_mul_of_nonneg_left hp₁ hs]
  · intro i
    have hpi : p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ => hp₀ j) (Finset.mem_univ i)
    unfold incidentScore
    rw [hsum]
    change 1 - (1 - s + s * ∑ j, p j) + (w i + (r - s) / 3 + s * p i) < t i
    change s < r at hsr
    have hwi : w i ≤ t i - r := (hw i).2
    linarith only [hwi, hsr, mul_le_mul_of_nonneg_left hpi hs]

theorem incidentThreshold_closed_copy (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (p : Fin 3 → ℝ) (hp : p ∈ incidentSimplex) (i : Fin 3) :
    (1 - a) • p ∈ incidentSimplex ∧ a ≤ incidentScore ((1 - a) • p) i := by
  have h := sub_nonneg.mpr ha.2
  have hsum : ∑ j, ((1 - a) • p) j ≤ 1 - a := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp.2 h
  have hpos (j : Fin 3) : 0 ≤ ((1 - a) • p) j := mul_nonneg h (hp.1 j)
  refine ⟨⟨hpos, hsum.trans (by linarith only [ha.1])⟩, ?_⟩
  unfold incidentScore
  linarith only [hsum, hpos i]

theorem incident_lipschitz_area (L : ℝ≥0) (f : Space → Space)
    (hf : LipschitzWith L f) (B : Set Space) :
    Measure.euclideanHausdorffMeasure 2 (f '' B) ≤
      (L : ℝ≥0∞)^2 * Measure.euclideanHausdorffMeasure 2 B := by
  have h : Measure.hausdorffMeasure (2 : ℝ) (f '' B) ≤
      (L : ℝ≥0∞)^2 * Measure.hausdorffMeasure (2 : ℝ) B := by
    simpa using hf.hausdorffMeasure_image_le (d := (2 : ℝ)) (by norm_num) B
  unfold Measure.euclideanHausdorffMeasure
  simp only [smul_apply]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h zero_le
    _ = _ := mul_left_comm _ _ _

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
  · rw [← hz, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact ENNReal.toReal_nonneg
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

theorem incident_four_certificate (o : Space) (A : (Fin 3 → ℝ) →ₗ[ℝ] Space)
    (t : Fin 3 → ℝ) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (c : Fin 4 → Cylinder)
    (hT : ∀ (i : Fin 3) p, p ∈ incidentSimplex →
      (o + A p ∈ (c i.castSucc).carrier ↔ t i ≤ incidentScore p i))
    (hCov : Covers ((fun p => o + A p) '' incidentSimplex) c) :
    ((∑ i, (1 - t i)^2) + (incidentRepairRadius t)^2) *
      minShadowArea ((fun p => o + A p) '' incidentSimplex) ≤ totalArea c := by
  let K := (fun p => o + A p) '' incidentSimplex
  have hi (i : Fin 3) : (1 - t i)^2 * minShadowArea K ≤ area (c i.castSucc).base := by
    apply incident_chart_price incidentSimplex o A _ 0 (sub_nonneg.mpr (ht i).2)
    intro p hp
    rw [zero_add]
    obtain ⟨hd, hscore⟩ := incidentThreshold_closed_copy _ (ht i) p hp i
    exact (hT i _ hd).mpr hscore
  have hr : (incidentRepairRadius t)^2 * minShadowArea K ≤ area (c (Fin.last 3)).base := by
    apply incident_price_endpoint ENNReal.toReal_nonneg (le_max_left _ _)
    intro s hs hsr
    obtain ⟨q, hq⟩ := incidentRepair_closed_copy t (fun i => (ht i).2) s hs.le hsr
    apply incident_chart_price incidentSimplex o A _ q hs.le
    intro p hp
    obtain ⟨hd, hmiss⟩ := hq p hp
    let x := o + A (q + s • p)
    have hx : x ∈ K := ⟨q + s • p, hd, rfl⟩
    obtain ⟨j, hj⟩ := hCov x hx
    exact Fin.lastCases (motive := fun k : Fin 4 =>
      x ∈ (c k).carrier → x ∈ (c (Fin.last 3)).carrier)
      id (fun i hxi => ((not_le_of_gt (hmiss i)) ((hT i _ hd).mp hxi)).elim) j hj
  change _ * minShadowArea K ≤ totalArea c
  calc
    _ = (∑ i, (1 - t i)^2 * minShadowArea K) + (incidentRepairRadius t)^2 *
        minShadowArea K := by rw [add_mul, Finset.sum_mul]
    _ ≤ (∑ i : Fin 3, area (c i.castSucc).base) + area (c (Fin.last 3)).base :=
      add_le_add (Finset.sum_le_sum fun i _ => hi i) hr
    _ = totalArea c := (Fin.sum_univ_castSucc (fun j : Fin 4 => area (c j).base)).symm

theorem incident_four_half (o : Space) (A : (Fin 3 → ℝ) →ₗ[ℝ] Space)
    (t : Fin 3 → ℝ) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (c : Fin 4 → Cylinder)
    (hT : ∀ (i : Fin 3) p, p ∈ incidentSimplex →
      (o + A p ∈ (c i.castSucc).carrier ↔ t i ≤ incidentScore p i))
    (hCov : Covers ((fun p => o + A p) '' incidentSimplex) c) :
    minShadowArea ((fun p => o + A p) '' incidentSimplex) / 2 ≤ totalArea c := by
  let K := (fun p => o + A p) '' incidentSimplex
  have hM : 0 ≤ minShadowArea K := by
    unfold minShadowArea
    refine le_csInf ?_ ?_
    · exact ⟨shadowArea K (c 0).axis, (c 0).axis, (c 0).unit_axis, rfl⟩
    · rintro a ⟨u, hu, rfl⟩
      exact ENNReal.toReal_nonneg
  change minShadowArea K / 2 ≤ totalArea c
  calc
    _ = (1/2 : ℝ) * minShadowArea K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (incidentRepair_price t) hM
    _ ≤ totalArea c := incident_four_certificate o A t ht c hT hCov

theorem incident_three_fifths :
    (∑ _i : Fin 3, (1 - 3/5 : ℝ)^2) + (incidentRepairRadius (fun _ => 3/5))^2 = 16/25 := by
  norm_num [incidentRepairRadius, Fin.sum_univ_three, min_def, max_def]

theorem incidentRepair_copy_scale_le (t q : Fin 3 → ℝ) (s : ℝ)
    (h : ∀ p ∈ incidentSimplex, q + s • p ∈ incidentSimplex ∧
      ∀ i, incidentScore (q + s • p) i ≤ t i) :
    s ≤ incidentRepairRadius t := by
  have hz : (0 : Fin 3 → ℝ) ∈ incidentSimplex := ⟨by simp, by simp⟩
  have hq : q ∈ incidentSimplex ∧ ∀ i, incidentScore q i ≤ t i := by
    simpa using h 0 hz
  let e : Fin 3 → ℝ := ![1, 0, 0]
  have he₁ : ∑ i, e i = 1 := by norm_num [e, Fin.sum_univ_three]
  have he : e ∈ incidentSimplex := by
    refine ⟨?_, he₁.le⟩
    intro i
    fin_cases i <;> norm_num [e]
  have hsum : (∑ i, q i) + s ≤ 1 := by
    have H := (h e he).1.2
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, he₁, mul_one] using H
  have hscore (i : Fin 3) : 1 - (∑ j, q j) + q i ≤ t i := hq.2 i
  have hcoord (i : Fin 3) : s ≤ t i := by linarith only [hsum, hscore i, hq.1.1 i]
  have hlast : s ≤ ((∑ i, t i) - 1) / 2 := by
    have h₀ := hscore 0
    have h₁ := hscore 1
    have h₂ := hscore 2
    simp only [Fin.sum_univ_three] at hsum h₀ h₁ h₂ ⊢
    linarith only [hsum, h₀, h₁, h₂]
  exact (le_min (hcoord 0) (le_min (hcoord 1) (le_min (hcoord 2) hlast))).trans
    (le_max_right _ _)
```
