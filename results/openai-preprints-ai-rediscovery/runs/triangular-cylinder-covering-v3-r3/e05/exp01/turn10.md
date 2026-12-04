```lean
noncomputable def sheetMap (a b c d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ((a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).prod
   (c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ))

lemma sheet_preimage (a b c d p q : ℝ) (S : Set (ℝ × ℝ)) (hd : a*d-b*c ≠ 0) :
    volume ((fun z : ℝ × ℝ => (a*z.1+b*z.2+p,c*z.1+d*z.2+q)) ⁻¹' S) =
      ENNReal.ofReal |(a*d-b*c)⁻¹| * volume S := by
  have hdet : LinearMap.det (sheetMap a b c d) = a*d-b*c := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, sheetMap,
      LinearEquiv.finTwoArrow]
  change volume ((sheetMap a b c d) ⁻¹' ((fun h => h+(p,q)) ⁻¹' S)) = _
  rw [Measure.addHaar_preimage_linearMap volume (by rwa [hdet]),
    hdet, measure_preimage_add_right]

lemma sheet_three_maps_bound {D A B E : Set (ℝ × ℝ)} {e f k l : ℝ}
    (he : |e| = 1) (hf : |f| = 1) (hj : f+e*k-l ≠ 0)
    (hcover : ∀ z ∈ D,
      let s := e*f*z.1-e*f/2*z.2-e*f/2
      let w := f*z.1+f/2*z.2-f/2
      (z.2,s) ∈ A ∨ (z.2,w) ∈ B ∨ (s-k*z.2,w-l*z.2) ∈ E) :
    volume D ≤ volume A + volume B + ENNReal.ofReal |(f+e*k-l)⁻¹| * volume E := by
  let S := (fun z : ℝ × ℝ => (0*z.1+1*z.2+0, e*f*z.1+(-e*f/2)*z.2+(-e*f/2))) ⁻¹' A
  let W := (fun z : ℝ × ℝ => (0*z.1+1*z.2+0, f*z.1+(f/2)*z.2+(-f/2))) ⁻¹' B
  let T := (fun z : ℝ × ℝ =>
    (e*f*z.1+(-e*f/2-k)*z.2+(-e*f/2), f*z.1+(f/2-l)*z.2+(-f/2))) ⁻¹' E
  have H : D ⊆ S ∪ W ∪ T := by
    intro z hz
    obtain h | h | h := hcover z hz
    · left; left
      change (_,_) ∈ A
      convert h using 2 <;> ring
    · left; right
      change (_,_) ∈ B
      convert h using 2 <;> ring
    · right
      change (_,_) ∈ E
      convert h using 2 <;> ring
  have h₁ : e ≠ 0 := by intro h; simp [h] at he
  have h₂ : f ≠ 0 := by intro h; simp [h] at hf
  have H₁ : volume S = volume A := by
    dsimp only [S]
    rw [sheet_preimage (hd := by simpa using mul_ne_zero h₁ h₂)]
    simp [abs_inv,abs_mul,he,hf]
  have H₂ : volume W = volume B := by
    dsimp only [W]
    rw [sheet_preimage (hd := by simpa using h₂)]
    simp [abs_inv,hf]
  have he2 : e^2 = 1 := by rw [← sq_abs,he]; norm_num
  have hdet : e*f*(f/2-l)-(-e*f/2-k)*f = e*f*(f+e*k-l) := by
    linear_combination -f*k*(he2)
  have H₃ : volume T = ENNReal.ofReal |(f+e*k-l)⁻¹| * volume E := by
    dsimp only [T]
    rw [sheet_preimage (hd := by rw [hdet]; exact mul_ne_zero (mul_ne_zero h₁ h₂) hj), hdet]
    simp [abs_inv,abs_mul,he,hf]
  calc
    volume D ≤ volume ((S ∪ W) ∪ T) := measure_mono H
    _ ≤ volume (S ∪ W) + volume T := measure_union_le _ _
    _ ≤ (volume S + volume W) + volume T := add_le_add_left (measure_union_le _ _) _
    _ = _ := by rw [H₁,H₂,H₃]

lemma sheet_best_signs (k l : ℝ) :
    ∃ e f : ℝ, |e| = 1 ∧ |f| = 1 ∧ |f+e*k-l| = 1+|k|+|l| := by
  rcases le_total 0 k with hk | hk <;> rcases le_total 0 l with hl | hl
  · exact ⟨-1,-1,by norm_num,by norm_num,by
      rw [abs_of_nonneg hk,abs_of_nonneg hl,abs_of_nonpos (by linarith : -1+(-1)*k-l ≤ 0)]
      ring⟩
  · exact ⟨1,1,by norm_num,by norm_num,by
      rw [abs_of_nonneg hk,abs_of_nonpos hl,abs_of_nonneg (by linarith : 0 ≤ 1+1*k-l)]
      ring⟩
  · exact ⟨1,-1,by norm_num,by norm_num,by
      rw [abs_of_nonpos hk,abs_of_nonneg hl,abs_of_nonpos (by linarith : -1+1*k-l ≤ 0)]
      ring⟩
  · exact ⟨-1,1,by norm_num,by norm_num,by
      rw [abs_of_nonpos hk,abs_of_nonpos hl,abs_of_nonneg (by linarith : 0 ≤ 1+(-1)*k-l)]
      ring⟩

noncomputable def sheetDomain : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2 ∈ Icc (z.1-1) (1-z.1)}

lemma sheetDomain_measurable : MeasurableSet sheetDomain := by
  change MeasurableSet
    (((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioc 0 1) ∩
      ({z : ℝ × ℝ | z.1-1 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ 1-z.1}))
  exact (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter
     (measurableSet_le measurable_snd (by fun_prop)))

open scoped Interval in
lemma sheetDomain_volume : volume sheetDomain = 1 := by
  classical
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply sheetDomain_measurable]
  have hsec (t : ℝ) : volume (Prod.mk t ⁻¹' sheetDomain) =
      (Ioc (0:ℝ) 1).indicator (fun y => ENNReal.ofReal (2-2*y)) t := by
    by_cases h : t ∈ Ioc (0:ℝ) 1
    · have hset : Prod.mk t ⁻¹' sheetDomain = Icc (t-1) (1-t) := by
        ext x
        change (t ∈ Ioc (0:ℝ) 1 ∧ x ∈ Icc (t-1) (1-t)) ↔ _
        exact and_iff_right h
      rw [hset,Real.volume_Icc,Set.indicator_of_mem h]
      congr 1
      ring
    · have hset : Prod.mk t ⁻¹' sheetDomain = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact h hx.1
      simp [hset,h]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioc]
  have hlin : IntervalIntegrable (fun t : ℝ => 2-2*t) volume 0 1 :=
    (show Continuous (fun t : ℝ => 2-2*t) by fun_prop).intervalIntegrable _ _
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun t : ℝ => 2-2*t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t ht
    change 0 ≤ 2-2*t
    linarith [ht.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hlin.1 hpos,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have he : (∫ t : ℝ in 0..1, 2-2*t) = 1 := by
    have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hm : IntervalIntegrable (fun t : ℝ => 2*t) volume 0 1 :=
      (show Continuous (fun t : ℝ => 2*t) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc hm,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
    norm_num
  simp [he]

lemma opposite_edge_third_cylinder {A B E : Set (ℝ × ℝ)} (k l : ℝ)
    (cover : ∀ x s w : ℝ, |s| ≤ (1+x)/2 → |w| ≤ (1-x)/2 →
      (x,s) ∈ A ∨ (x,w) ∈ B ∨ (s-k*x,w-l*x) ∈ E) :
    1 ≤ volume A + volume B + ENNReal.ofReal (1+|k|+|l|)⁻¹ * volume E := by
  obtain ⟨e,f,he,hf,H⟩ := sheet_best_signs k l
  have hn : f+e*k-l ≠ 0 := by
    intro h
    rw [h,abs_zero] at H
    linarith [abs_nonneg k, abs_nonneg l]
  rw [← sheetDomain_volume, ← H, ← abs_inv]
  apply sheet_three_maps_bound he hf hn
  intro z hz
  obtain ⟨⟨ht,_⟩,hx,hy⟩ := hz
  apply cover
  · rw [show e*f*z.1-e*f/2*z.2-e*f/2 = e*f*(z.1-(1+z.2)/2) by ring,
      abs_mul,abs_mul,he,hf,one_mul,one_mul,abs_le]
    constructor <;> linarith
  · rw [show f*z.1+f/2*z.2-f/2 = f*(z.1-(1-z.2)/2) by ring,
      abs_mul,hf,one_mul,abs_le]
    constructor <;> linarith
```
