```lean
open Set MeasureTheory

private abbrev StripePlane := EuclideanSpace ℝ (Fin 2)

private noncomputable def stripeCoord (i : Fin 3) : Space →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap

private noncomputable def stripeQuot (j : Fin 4) : Space →ₗ[ℝ] ℝ × ℝ :=
  let x := stripeCoord 0
  let s := (Real.sqrt 2)⁻¹ • stripeCoord 1
  let w := (Real.sqrt 2)⁻¹ • stripeCoord 2
  ![x.prod s, x.prod w, (s+(2:ℝ)⁻¹ • x).prod w, (s-(2:ℝ)⁻¹ • x).prod w] j

private noncomputable def stripePoint (x s w : ℝ) : Space :=
  WithLp.toLp 2 ![x, Real.sqrt 2 * s, Real.sqrt 2 * w]

private def stripeTetra : Set Space :=
  {z | ∃ x s w : ℝ, 2*|s| ≤ 1+x ∧ 2*|w| ≤ 1-x ∧ z = stripePoint x s w}

private lemma stripeQuot_point (j : Fin 4) (x s w : ℝ) :
    stripeQuot j (stripePoint x s w) = ![(x,s),(x,w),(s+x/2,w),(s-x/2,w)] j := by
  have h : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases j <;> apply Prod.ext <;>
    simp [stripeQuot,stripeCoord,stripePoint,smul_eq_mul,← mul_assoc,h,div_eq_inv_mul]

private lemma stripeFinite_of_signed
    (signed : ∀ (C X U V : Set (ℝ × ℝ)), MeasurableSet C → MeasurableSet X →
      MeasurableSet U → MeasurableSet V →
      (∀ x s w : ℝ, 2*|s| ≤ 1+x → 2*|w| ≤ 1-x →
        (x,s) ∈ C ∨ (x,w) ∈ X ∨ (s+x/2,w) ∈ U ∨ (s-x/2,w) ∈ V) →
      1 ≤ volume C + (volume X + (volume U + volume V)))
    {m : ℕ} (c : Fin m → Cylinder) (d : Fin m → Fin 4)
    (haxis : ∀ i, stripeQuot (d i) (c i).axis = 0)
    (hc : Covers stripeTetra c) :
    1 ≤ ∑ i, volume (stripeQuot (d i) '' (c i).base) := by
  classical
  let B (i : Fin m) := toMeasurable volume (stripeQuot (d i) '' (c i).base)
  let A (j : Fin 4) := ⋃ i : Fin m, if d i = j then B i else ∅
  have hm (j : Fin 4) : MeasurableSet (A j) := by
    apply MeasurableSet.iUnion
    intro i
    split_ifs
    · exact measurableSet_toMeasurable ..
    · exact MeasurableSet.empty
  have hcover (x s w : ℝ) (hs : 2*|s| ≤ 1+x) (hw : 2*|w| ≤ 1-x) :
      (x,s) ∈ A 0 ∨ (x,w) ∈ A 1 ∨ (s+x/2,w) ∈ A 2 ∨ (s-x/2,w) ∈ A 3 := by
    obtain ⟨i,b,hb,r,hr⟩ := hc (stripePoint x s w) ⟨x,s,w,hs,hw,rfl⟩
    have H : stripeQuot (d i) (stripePoint x s w) ∈ A (d i) := by
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      simp only [ite_true,eq_self]
      apply subset_toMeasurable
      refine ⟨b,hb,?_⟩
      rw [hr,map_add,map_smul,haxis,smul_zero,add_zero]
    rw [stripeQuot_point] at H
    generalize d i = j at H
    fin_cases j
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr (Or.inl H))
    · exact Or.inr (Or.inr (Or.inr H))
  calc
    1 ≤ ∑ j, volume (A j) := by
      simpa only [Fin.sum_univ_succ,Fin.succ_zero_eq_one,
        show (1 : Fin 2).succ = 2 by decide, show (1 : Fin 3).succ = 2 by decide,
        show (2 : Fin 3).succ = 3 by decide,
        Finset.univ_eq_empty,Finset.sum_empty,add_zero] using
        signed _ _ _ _ (hm 0) (hm 1) (hm 2) (hm 3) hcover
    _ ≤ ∑ j : Fin 4, ∑ i : Fin m, if d i = j then volume (B i) else 0 := by
      apply Finset.sum_le_sum
      intro j _
      refine (measure_iUnion_fintype_le volume _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> simp_all
    _ = _ := by
      rw [Finset.sum_comm]
      simp [B]

private noncomputable def stripeEu : ℝ × ℝ → StripePlane :=
  WithLp.toLp 2 ∘ (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm

private lemma stripeEu_pres : MeasurePreserving stripeEu volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    (MeasurePreserving.symm _ (volume_preserving_piFinTwo (fun _ => ℝ)))

private lemma stripeEu_dist (a b : ℝ × ℝ) :
    dist (stripeEu a) (stripeEu b) ^ 2 = (a.1-b.1)^2 + (a.2-b.2)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

private noncomputable def stripeNormQ (j : Fin 4) (p : Space) : StripePlane :=
  stripeEu ((stripeQuot j p).1,Real.sqrt 2 * (stripeQuot j p).2)

private lemma stripe_norm_bound (j : Fin 4) (p : Space) :
    (stripeQuot j p).1^2 + (Real.sqrt 2 * (stripeQuot j p).2)^2 ≤ ‖p‖^2 := by
  let q := Real.sqrt 2
  have hq : q ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have can (a : ℝ) : q*(q⁻¹*a) = a := by rw [← mul_assoc,mul_inv_cancel₀ hq,one_mul]
  have hy : 2*(q⁻¹*p 1)^2 = (p 1)^2 := by
    rw [mul_pow, inv_pow, show q^2 = 2 from Real.sq_sqrt (by norm_num)]
    ring
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  fin_cases j
  · change (p 0)^2 + (q*(q⁻¹*p 1))^2 ≤ (p 0)^2+(p 1)^2+(p 2)^2
    rw [can]
    linarith [sq_nonneg (p 2)]
  · change (p 0)^2 + (q*(q⁻¹*p 2))^2 ≤ (p 0)^2+(p 1)^2+(p 2)^2
    rw [can]
    linarith [sq_nonneg (p 1)]
  · change (q⁻¹*p 1 + (2:ℝ)⁻¹*p 0)^2 + (q*(q⁻¹*p 2))^2 ≤ (p 0)^2+(p 1)^2+(p 2)^2
    rw [can]
    nlinarith only [hy,sq_nonneg (q⁻¹*p 1-(2:ℝ)⁻¹*p 0),sq_nonneg (p 0)]
  · change (q⁻¹*p 1 - (2:ℝ)⁻¹*p 0)^2 + (q*(q⁻¹*p 2))^2 ≤ (p 0)^2+(p 1)^2+(p 2)^2
    rw [can]
    nlinarith only [hy,sq_nonneg (q⁻¹*p 1+(2:ℝ)⁻¹*p 0),sq_nonneg (p 0)]

private lemma stripeNormQ_lip (j : Fin 4) : LipschitzWith 1 (stripeNormQ j) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [NNReal.coe_one,one_mul]
  apply (sq_le_sq₀ (dist_nonneg _ _) (dist_nonneg _ _)).mp
  have H := stripe_norm_bound j (a-b)
  rw [map_sub] at H
  unfold stripeNormQ
  rw [stripeEu_dist,dist_eq_norm]
  simpa only [Prod.fst_sub,Prod.snd_sub,mul_sub] using H

private lemma stripeNormQ_area (j : Fin 4) (S : Set Space) :
    volume (stripeNormQ j '' S) ≤ Measure.euclideanHausdorffMeasure 2 S := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  have H := (stripeNormQ_lip j).hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) S
  simp only [ENNReal.coe_one,one_rpow,one_mul] at H
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply,smul_eq_mul]
  gcongr

private lemma stripeQuot_area (j : Fin 4) (S : Set Space) :
    volume (stripeQuot j '' S) ≤
      ENNReal.ofReal (Real.sqrt 2)⁻¹ * Measure.euclideanHausdorffMeasure 2 S := by
  let q := Real.sqrt 2
  have hq : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  let R := toMeasurable volume (stripeNormQ j '' S)
  have hR : MeasurableSet R := measurableSet_toMeasurable ..
  let T := stripeEu ⁻¹' R
  have hT : MeasurableSet T := stripeEu_pres.measurable hR
  have hp : MeasurePreserving (fun t : ℝ => q*t) volume
      (ENNReal.ofReal |q⁻¹| • volume) := ⟨by fun_prop, Real.map_volume_mul_left hq.ne'⟩
  have hp₂ := (MeasurePreserving.id (volume : Measure ℝ)).prod hp
  calc
    volume (stripeQuot j '' S) ≤ volume (Prod.map id (fun t : ℝ => q*t) ⁻¹' T) := by
      apply measure_mono
      rintro _ ⟨b,hb,rfl⟩
      exact subset_toMeasurable _ _ ⟨b,hb,rfl⟩
    _ = ((volume : Measure ℝ).prod (ENNReal.ofReal |q⁻¹| • volume)) T :=
      hp₂.measure_preimage hT.nullMeasurableSet
    _ = ENNReal.ofReal q⁻¹ * volume (stripeNormQ j '' S) := by
      rw [Measure.prod_smul_right, Measure.smul_apply, smul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr hq.le)]
      congr 1
      exact (stripeEu_pres.measure_preimage hR.nullMeasurableSet).trans (measure_toMeasurable ..)
    _ ≤ _ := mul_le_mul le_rfl (stripeNormQ_area j S) bot_le bot_le
```
