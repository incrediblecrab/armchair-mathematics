```lean
open scoped Pointwise Topology
open Filter

theorem gamma_nonneg' {m : ℕ} (u : E m) : 0 ≤ gamma u :=
  (Finset.sum_nonneg fun i _ => le_max_right (u i) 0).trans (le_max_left _ _)

theorem gamma_smul' {m : ℕ} (u : E m) {t : ℝ} (ht : 0 ≤ t) :
    gamma (t • u) = t * gamma u := by
  have hm (a : ℝ) : max (t * a) 0 = t * max a 0 := by
    rcases le_total a 0 with h | h
    · simp [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht h)]
    · simp [max_eq_left h, max_eq_left (mul_nonneg ht h)]
  change max (∑ i, max (t * u i) 0) (∑ i, max (-(t * u i)) 0) = _
  simp only [← mul_neg, hm, ← Finset.mul_sum, gamma]
  rcases le_total (∑ i, max (u i) 0) (∑ i, max (-(u i)) 0) with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h ht)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h ht)]

theorem simplex_compact' (m : ℕ) : IsCompact (simplex m) :=
  Set.Finite.isCompact_convexHull ℝ
    ((Set.finite_range (fun i : Fin m => EuclideanSpace.single i (1 : ℝ))).insert 0)

theorem simplex_convex' (m : ℕ) : Convex ℝ (simplex m) := convex_convexHull _ _

theorem simplex_sweep_sub' {m : ℕ} (u : E m) {t : ℝ} (ht : 0 ≤ t) :
    simplex m + ((fun s : ℝ => s • u) '' Icc 0 t) ⊆
      (fun y : E m => -(t • posPart (-u)) + y) '' coordSimplex m (1 + t * gamma u) := by
  rintro x ⟨z, hz, _, ⟨s, hs, rfl⟩, rfl⟩
  rw [simplex_eq_coordSimplex] at hz
  refine ⟨t • posPart (-u) + (z + s • u), ⟨?_, ?_⟩, by abel⟩
  · intro i
    change 0 ≤ t * max (-(u i)) 0 + (z i + s * u i)
    rcases le_total (u i) 0 with hi | hi
    · rw [max_eq_left (neg_nonneg.mpr hi)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hi, hz.1 i]
    · rw [max_eq_right (neg_nonpos.mpr hi)]
      linarith [mul_nonneg hs.1 hi, hz.1 i]
  · change ∑ i, (t * max (-(u i)) 0 + (z i + s * u i)) ≤ _
    have hid (a : ℝ) : a = max a 0 - max (-a) 0 := by
      rcases le_total a 0 with h | h
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    have hsum : ∑ i, u i = (∑ i, max (u i) 0) - ∑ i, max (-(u i)) 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hid _
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    have ha : (∑ i, max (u i) 0) ≤ gamma u := le_max_left _ _
    have hb : (∑ i, max (-(u i)) 0) ≤ gamma u := le_max_right _ _
    nlinarith [hz.2, mul_le_mul_of_nonneg_left ha hs.1,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.2)]

theorem bodyVolume_mono_compact' {m : ℕ} {S T : Set (E m)}
    (hT : IsCompact T) (h : S ⊆ T) : bodyVolume S ≤ bodyVolume T :=
  ENNReal.toReal_mono hT.measure_lt_top.ne (measure_mono h)

theorem bodyVolume_coord' (m : ℕ) {r : ℝ} (hr : 0 < r) :
    bodyVolume (coordSimplex m r) = r ^ m * bodyVolume (simplex m) := by
  rw [coordSimplex_eq_dilate hr]
  change (volume (r • simplex m)).toReal = _
  rw [Measure.addHaar_smul_of_nonneg volume hr.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  simp [E, bodyVolume]

theorem simplex_projection_upper' {m : ℕ} (u : E m) (hu : ‖u‖ = 1) :
    projectionVolume (simplex m) u ≤ (m : ℝ) * bodyVolume (simplex m) * gamma u := by
  let V := bodyVolume (simplex m)
  let a := gamma u
  have hd : HasDerivAt (fun t : ℝ => (1 + t*a)^m * V) ((m : ℝ)*V*a) 0 := by
    convert (((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1).pow m).mul_const V) using 1 <;>
      simp [id] <;> ring
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hr : 0 < 1 + t * gamma u := by
    linarith [mul_nonneg ht.le (gamma_nonneg' u)]
  have hc : IsCompact (coordSimplex m (1 + t * gamma u)) := by
    rw [coordSimplex_eq_dilate hr]
    exact (simplex_compact' m).image (continuous_const.smul continuous_id)
  have h := bodyVolume_mono_compact' (hc.image (continuous_const.add continuous_id))
    (simplex_sweep_sub' u ht.le)
  rw [bodyVolume_segment_extrusion _ (simplex_compact' m) (simplex_convex' m) u hu ht.le,
    bodyVolume_translate, bodyVolume_coord' m hr] at h
  simp only [zero_add, zero_mul, add_zero, one_pow, one_mul, smul_eq_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  dsimp only [V, a]
  linarith only [h]

theorem projection_loss_le' {d : ℕ} (K : Set (E d)) (hK : IsCompact K)
    (hc : Convex ℝ K) (u : E d) (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    bodyVolume K - bodyVolume (K ∩ ((fun y : E d => t • u + y) '' K)) ≤
      t * projectionVolume K u := by
  let T := (fun y : E d => t • u + y) '' K
  let S := (fun r : ℝ => r • u) '' Icc 0 t
  have hT : IsCompact T := hK.image (continuous_const.add continuous_id)
  have hS : IsCompact S := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hsub : K ∪ T ⊆ K + S := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · exact ⟨x, hx, 0, ⟨0, ⟨le_rfl, ht⟩, zero_smul _ _⟩, add_zero _⟩
    · exact ⟨z, hz, t • u, ⟨t, ⟨ht, le_rfl⟩, rfl⟩, add_comm _ _⟩
  have h := bodyVolume_mono_compact' (hK.add hS) hsub
  change bodyVolume (K ∪ T) ≤ bodyVolume (K + ((fun r : ℝ => r • u) '' Icc 0 t)) at h
  rw [bodyVolume_segment_extrusion _ hK hc u hu ht] at h
  have he : volume (K ∪ T) + volume (K ∩ T) = volume K + volume T := by
    first | exact measure_union_add_inter K hT.measurableSet
          | exact measure_union_add_inter hT.measurableSet K
          | exact?
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (hK.union hT).measure_lt_top.ne
    (hK.inter_right hT.isClosed).measure_lt_top.ne,
    ENNReal.toReal_add hK.measure_lt_top.ne hT.measure_lt_top.ne] at he'
  change bodyVolume (K ∪ T) + bodyVolume (K ∩ T) = bodyVolume K + bodyVolume T at he'
  have htvol : bodyVolume T = bodyVolume K := bodyVolume_translate _ _
  change bodyVolume K - bodyVolume (K ∩ T) ≤ _
  linarith only [he', htvol, h]

theorem projection_lower_of_overlap' {d m : ℕ} (K : Set (E d)) (hK : IsCompact K)
    (hc : Convex ℝ K) (u : E d) (hu : ‖u‖ = 1) (a b : ℝ)
    (ho : ∀ᶠ t : ℝ in 𝓝[>] 0, bodyVolume (K ∩ ((fun y : E d => t • u + y) '' K)) =
      bodyVolume K * (1-t*a)^m * (1-t*b)^m) :
    (m : ℝ) * bodyVolume K * (a+b) ≤ projectionVolume K u := by
  let V := bodyVolume K
  have ha := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const a)).pow m
  have hb := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const b)).pow m
  have hd : HasDerivAt (fun t : ℝ => V - V * (1-t*a)^m * (1-t*b)^m)
      ((m : ℝ) * V * (a+b)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) V).sub ((ha.const_mul V).mul hb) using 1 <;>
      simp [id] <;> ring
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, ho] with t ht he
  change 0 < t at ht
  have h := projection_loss_le' K hK hc u hu ht.le
  rw [he] at h
  simp only [zero_add, zero_mul, sub_zero, one_pow, mul_one, sub_self, smul_eq_mul]
  rw [← div_eq_inv_mul, div_le_iff₀ ht]
  dsimp only [V]
  linarith only [h]

#check LinearIsometryEquiv.ofFinrankEq
#check LinearIsometryEquiv.ofEqFinrank
#check WithLp.prod_inner_apply
#check WithLp.inner_apply
#check WithLp.linearEquiv
#check WithLp.prodContinuousLinearEquiv
#check WithLp.volume_preserving_ofLp
#check MeasureTheory.volume_preserving_piFinSuccAbove
#check MeasureTheory.measurePreserving_piFinSuccAbove
#check MeasurableEquiv.measurePreserving_piFinSuccAbove
#check MeasurableEquiv.volume_preserving_piFinSuccAbove
#check integral_pow
#check intervalIntegral.integral_comp_sub_left
#check ofReal_integral_eq_lintegral_ofReal
#check integral_Icc_eq_integral_Ioc
#check intervalIntegral.integral_of_le
#check MeasureTheory.Measure.map_linearMap_addHaar_pi_eq_smul_addHaar
#check LinearEquiv.volume_image
#check LinearEquiv.addHaar_image
#check Convex.interior_nonempty_iff_affineSpan_eq_top
#check Convex.interior_nonempty_iff_measure_pos
```
