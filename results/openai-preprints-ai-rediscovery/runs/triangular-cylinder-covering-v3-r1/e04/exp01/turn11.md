```lean
noncomputable section

private theorem edgeMoment_stretch (q : ℝ) (hq : 0 < q) :
    Measure.map (Prod.map (fun x : ℝ => q*x) (id : ℝ → ℝ))
      (volume : Measure (ℝ × ℝ)) = ENNReal.ofReal q⁻¹ • volume := by
  simpa only [Real.map_volume_mul_left hq.ne', abs_of_pos (inv_pos.mpr hq),
    Measure.map_id, Measure.prod_smul_left, ← Measure.volume_eq_prod ℝ ℝ] using
    (Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
      (measurable_const.mul measurable_id : Measurable (fun x : ℝ => q*x))
      (measurable_id : Measurable (id : ℝ → ℝ))).symm

theorem edgeMoment_finite_tilt (μ : Measure Space) (e v w : Space) (δ : ℝ)
    (hd : Measure.map (fun z : Space =>
      ((inner ℝ v z - δ * inner ℝ e z) / Real.sqrt (1+δ^2), inner ℝ w z)) μ ≤ volume) :
    Measure.map (fun z : Space =>
      (inner ℝ v z - δ * inner ℝ e z, inner ℝ w z)) μ ≤
      ENNReal.ofReal (Real.sqrt (1+δ^2))⁻¹ • volume := by
  let q := Real.sqrt (1+δ^2)
  have hq : 0 < q := by dsimp [q]; positivity
  let f := fun z : Space => ((inner ℝ v z - δ * inner ℝ e z) / q, inner ℝ w z)
  let g := Prod.map (fun x : ℝ => q*x) (id : ℝ → ℝ)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by
    exact (measurable_const.mul measurable_id).prodMap measurable_id
  have h := Measure.map_mono (f := g) hd hg
  change Measure.map g (Measure.map f μ) ≤ Measure.map g volume at h
  rw [Measure.map_map hg hf, show Measure.map g volume =
    ENNReal.ofReal q⁻¹ • volume from edgeMoment_stretch q hq] at h
  have heq : g ∘ f = fun z : Space =>
      (inner ℝ v z - δ * inner ℝ e z, inner ℝ w z) := by
    funext z
    apply Prod.ext
    · change q * ((inner ℝ v z - δ * inner ℝ e z)/q) = _
      field_simp [hq.ne']
    · rfl
  rwa [heq] at h

theorem edgeMoment_tilt_frame (e v : Space) (δ : ℝ)
    (he : inner ℝ e e = 1) (hv : inner ℝ v v = 1) (hev : inner ℝ e v = 0) :
    let q := Real.sqrt (1+δ^2)
    let n := q⁻¹ • (e + δ • v)
    let t := q⁻¹ • (v - δ • e)
    inner ℝ n n = 1 ∧ inner ℝ t t = 1 ∧ inner ℝ n t = 0 ∧
      ∀ z : Space, inner ℝ t z = (inner ℝ v z - δ * inner ℝ e z)/q := by
  dsimp only
  have hve : inner ℝ v e = 0 := (real_inner_comm _ _).trans hev
  have hq := Real.sq_sqrt (by positivity : 0 ≤ 1+δ^2)
  have hpos : 0 < Real.sqrt (1+δ^2) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    try intro z
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, he, hv, hev, hve]
    field_simp [hpos.ne'] <;> nlinarith only [hq]

end
```
