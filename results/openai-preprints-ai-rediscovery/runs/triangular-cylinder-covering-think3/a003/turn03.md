```lean
private theorem quotientChart_calibration
    (u : Space) (hu : ‖u‖ = 1)
    (F : Space →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (hs : Function.Surjective F)
    (hk : ∀ x, F x = 0 ↔ ∃ t : ℝ, x = t • u) :
    ∃ (J : ℝ) (G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Space),
      0 < J ∧ (∀ x, G (F x) = projection u x) ∧ (∀ y, F (G y) = y) ∧
      ∀ s : Set Space, Measure.euclideanHausdorffMeasure 2 (projection u '' s) =
        ENNReal.ofReal J * volume (F '' s) := by
  classical
  let V := EuclideanSpace ℝ (Fin 2)
  let φ : Space →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner ℝ u x
      map_add' := fun x y => inner_add_right _ _ _
      map_smul' := by
        intro t x
        exact real_inner_smul_right _ _ _ }
  let W := φ.ker
  have hFu : F u = 0 := (hk u).2 ⟨1, by simp⟩
  have hP (x : Space) : projection u x ∈ W := by
    change inner ℝ u (x - (inner ℝ u x) • u) = 0
    simp [inner_sub_right, real_inner_smul_right, hu]
  have hFP (x : Space) : F (projection u x) = F x := by
    simp [projection, hFu]
  let f : W →ₗ[ℝ] V := F.comp W.subtype
  have hfi : Function.Injective f := by
    intro x y he
    change F x.val = F y.val at he
    obtain ⟨r, hr⟩ := (hk (x.val - y.val)).1 (by rw [map_sub, he, sub_self])
    have hx : inner ℝ u x.val = 0 := x.property
    have hy : inner ℝ u y.val = 0 := y.property
    have H := congrArg (fun z : Space => inner ℝ u z) hr
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one, hx, hy, sub_self] at H
    apply Subtype.ext
    apply sub_eq_zero.mp
    simpa [← H] using hr
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨⟨projection u x, hP x⟩, hFP x⟩
  let B : W ≃ₗ[ℝ] V := LinearEquiv.ofBijective f ⟨hfi, hfs⟩
  let G : V →ₗ[ℝ] Space := W.subtype.comp B.symm.toLinearMap
  have hFG (y : V) : F (G y) = y := B.apply_symm_apply y
  have hGF (x : Space) : G (F x) = projection u x := by
    let p : W := ⟨projection u x, hP x⟩
    have he : B p = F x := hFP x
    exact congrArg Subtype.val (show B.symm (F x) = p by rw [← he, B.symm_apply_apply])
  let I : W ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ W).repr.trans
    (((stdOrthonormalBasis ℝ V).reindex (finCongr B.finrank_eq.symm)).repr.symm)
  let T : V ≃ₗ[ℝ] V := B.symm.trans I.toLinearEquiv
  let j : V → Space := fun y => (I.symm y : W).val
  have hj : Isometry j := fun x y => I.symm.isometry x y
  have hjT (y : V) : j (T y) = G y :=
    congrArg Subtype.val (I.symm_apply_apply (B.symm y))
  have hd : T.toLinearMap.det ≠ 0 := by
    intro hz
    have he : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => T.apply_symm_apply x
    have hh := congrArg LinearMap.det he
    rw [LinearMap.det_comp, hz, zero_mul] at hh
    simp at hh
  have hv : (Measure.euclideanHausdorffMeasure 2 : Measure V) = volume := by
    have h : Module.finrank ℝ V = 2 := by simp [V]
    have he : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ V) : Measure V) =
        volume := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
    simpa only [h] using he
  refine ⟨|T.toLinearMap.det|, G, abs_pos.mpr hd, hGF, hFG, ?_⟩
  intro s
  have he : j '' (T '' (F '' s)) = projection u '' s := by
    simp only [Set.image_image, hjT, hGF]
  rw [← he, hj.euclideanHausdorffMeasure_image, hv]
  exact Measure.addHaar_image_linearMap volume T.toLinearMap (F '' s)

set_option maxHeartbeats 1600000 in
theorem half_shadow_of_measurable_quotient_chart_price
    {K : Set Space} {m : ℕ} {c : Fin m → Cylinder} (hc : Covers K c)
    (F : Fin m → Space →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hs : ∀ i, Function.Surjective (F i))
    (hk : ∀ i x, F i x = 0 ↔ ∃ t : ℝ, x = t • (c i).axis)
    (hprice : ∀ B : Fin m → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, MeasurableSet (B i)) → (∀ i, volume (B i) ≠ ⊤) →
      (∀ x ∈ K, ∃ i, F i x ∈ B i) →
      (1 / 2 : ℝ) ≤ ∑ i, (volume (B i)).toReal / (volume (F i '' K)).toReal) :
    minShadowArea K / 2 ≤ totalArea c := by
  classical
  choose J G hJ hGF hFG hscale using fun i =>
    quotientChart_calibration (c i).axis (c i).unit_axis (F i) (hs i) (hk i)
  let B := fun i => F i '' (c i).base
  have hfix (i) (x : Space) (hx : x ∈ (c i).base) :
      projection (c i).axis x = x := by
    simp [projection, (c i).perpendicular x hx]
  have hmeas (i) : MeasurableSet (B i) := by
    have he : B i = G i ⁻¹' (c i).base := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change G i (F i x) ∈ (c i).base
        rwa [hGF, hfix i x hx]
      · intro hy
        exact ⟨G i y, hy, hFG i y⟩
    rw [he]
    exact (G i).continuous_of_finiteDimensional.measurable (c i).measurable
  have hbase (i) : Measure.euclideanHausdorffMeasure 2 (c i).base =
      ENNReal.ofReal (J i) * volume (B i) := by
    have he : projection (c i).axis '' (c i).base = (c i).base := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hfix i y hy]
      · exact fun hx => ⟨x, hx, hfix i x hx⟩
    simpa only [he, B] using hscale i (c i).base
  have hfinite (i) : volume (B i) ≠ ⊤ := by
    intro ht
    apply (c i).finite_area
    simpa [ht, (ENNReal.ofReal_pos.mpr (hJ i)).ne'] using hbase i
  have hcov : ∀ x ∈ K, ∃ i, F i x ∈ B i := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    rw [quarterGrid_carrier_eq_preimage] at hi
    refine ⟨i, projection (c i).axis x, hi, ?_⟩
    rw [← hGF i, hFG i]
  have hrel := hprice B hmeas hfinite hcov
  have hmin (i) : minShadowArea K ≤ shadowArea K (c i).axis := by
    apply csInf_le (s := {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u})
    · refine ⟨0, ?_⟩
      rintro x ⟨u, hu, rfl⟩
      exact ENNReal.toReal_nonneg
    · exact ⟨(c i).axis, (c i).unit_axis, rfl⟩
  have hterm (i) : minShadowArea K *
      ((volume (B i)).toReal / (volume (F i '' K)).toReal) ≤ area (c i).base := by
    calc
      _ ≤ shadowArea K (c i).axis *
          ((volume (B i)).toReal / (volume (F i '' K)).toReal) :=
        mul_le_mul_of_nonneg_right (hmin i)
          (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ ≤ _ := by
        unfold shadowArea area
        rw [hscale i K, hbase i, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (hJ i).le]
        by_cases hz : (volume (F i '' K)).toReal = 0
        · simpa [hz] using mul_nonneg (hJ i).le (ENNReal.toReal_nonneg (a := volume (B i)))
        · exact le_of_eq (by field_simp)
  by_cases hm : 0 ≤ minShadowArea K
  · calc
      minShadowArea K / 2 = minShadowArea K * (1/2) := by ring
      _ ≤ minShadowArea K *
          (∑ i, (volume (B i)).toReal / (volume (F i '' K)).toReal) :=
        mul_le_mul_of_nonneg_left hrel hm
      _ = _ := Finset.mul_sum _ _ _
      _ ≤ totalArea c := Finset.sum_le_sum fun i _ => hterm i
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm) (by norm_num)).trans
      (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)

theorem half_shadow_of_common_chart_section
    {K : Set Space} {m : ℕ} {c : Fin m → Cylinder} (hc : Covers K c)
    (F : Fin m → Space →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hs : ∀ i, Function.Surjective (F i))
    (hk : ∀ i x, F i x = 0 ↔ ∃ t : ℝ, x = t • (c i).axis)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : 0 < volume S) (hSf : volume S ≠ ⊤)
    (hsection : ∀ y ∈ S, ∃ x ∈ K, ∀ i, F i x = y)
    (hupper : ∀ i, volume (F i '' K) ≤ 2 * volume S) :
    minShadowArea K / 2 ≤ totalArea c := by
  classical
  apply half_shadow_of_measurable_quotient_chart_price hc F hs hk
  intro B _ hB hcov
  have hsub : S ⊆ ⋃ i, B i := by
    intro y hy
    obtain ⟨x, hx, he⟩ := hsection y hy
    obtain ⟨i, hi⟩ := hcov x hx
    exact Set.mem_iUnion.mpr ⟨i, he i ▸ hi⟩
  have hcost : volume S ≤ ∑ i, volume (B i) := by
    exact (measure_mono hsub).trans (by simpa only [tsum_fintype] using
      (measure_iUnion_le (μ := volume) B))
  have hspos : 0 < (volume S).toReal := ENNReal.toReal_pos hS.ne' hSf
  have hsum : (volume S).toReal ≤ ∑ i, (volume (B i)).toReal := by
    have he : ENNReal.ofReal (∑ i, (volume (B i)).toReal) = ∑ i, volume (B i) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hB i)
    rw [← he] at hcost
    simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
  have h2f : (2 : ENNReal) * volume S ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hSf
  have hden (i : Fin m) : 0 < (volume (F i '' K)).toReal ∧
      (volume (F i '' K)).toReal ≤ 2 * (volume S).toReal := by
    have hlo : volume S ≤ volume (F i '' K) := by
      apply measure_mono
      intro y hy
      obtain ⟨x, hx, he⟩ := hsection y hy
      exact ⟨x, hx, he i⟩
    exact ⟨ENNReal.toReal_pos (hS.trans_le hlo).ne' (ne_top_of_le_ne_top h2f (hupper i)),
      by simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono h2f (hupper i)⟩
  calc
    (1 / 2 : ℝ) = (volume S).toReal / (2 * (volume S).toReal) := by
      field_simp [hspos.ne']
    _ ≤ (∑ i, (volume (B i)).toReal) / (2 * (volume S).toReal) :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = ∑ i, (volume (B i)).toReal / (2 * (volume S).toReal) := Finset.sum_div _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_left ENNReal.toReal_nonneg (hden i).1 (hden i).2
```
