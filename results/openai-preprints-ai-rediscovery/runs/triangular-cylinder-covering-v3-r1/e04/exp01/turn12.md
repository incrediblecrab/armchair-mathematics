```lean
noncomputable section

private theorem edgeMoment_stretch (q : ℝ) (hq : 0 < q) :
    Measure.map (Prod.map (fun x : ℝ => q*x) (id : ℝ → ℝ))
      (volume : Measure (ℝ × ℝ)) = ENNReal.ofReal q⁻¹ • volume := by
  have hm : Measurable (fun x : ℝ => q*x) := measurable_const.mul measurable_id
  have h := (Measure.map_prod_map (f := fun x : ℝ => q*x) (g := (id : ℝ → ℝ))
    (volume : Measure ℝ) (volume : Measure ℝ) hm measurable_id).symm
  simpa only [Real.map_volume_mul_left hq.ne', abs_of_pos (inv_pos.mpr hq),
    Measure.map_id, Measure.prod_smul_left, ← Measure.volume_eq_prod ℝ ℝ] using h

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

-- This identity does not require the measure to attain the target mass.
-- The cyclic sum of the hidden fourth moments is entirely visible in the
-- three short-pair marginals. The signs can be chosen independently.
private def edgeMoment_hidden (a b c σ : ℝ) : ℝ :=
  let x := (b+σ*c)/2
  let y := (b-σ*c)/2
  (a^2+8*x^2-1/2)*y^2 - (a^2-1/2)*(a^2-x^2)

theorem edgeMoment_visible_cycle (a b c σ τ υ : ℝ)
    (hσ : σ^2=1) (hτ : τ^2=1) (hυ : υ^2=1) :
    edgeMoment_hidden a b c σ + edgeMoment_hidden b c a τ +
      edgeMoment_hidden c a b υ = 0 := by
  have he (A B C S : ℝ) (hS : S^2=1) :
      edgeMoment_hidden A B C S =
        (A^2-1/2)*(B^2+C^2)/2 + (B^2-C^2)^2/2 - (A^2-1/2)*A^2 := by
    calc
      _ = (A^2-1/2)*(B^2+S^2*C^2)/2 +
          (B^2-S^2*C^2)^2/2 - (A^2-1/2)*A^2 := by unfold edgeMoment_hidden; ring
      _ = _ := by rw [hS]; ring
  rw [he _ _ _ _ hσ, he _ _ _ _ hτ, he _ _ _ _ hυ]
  ring

theorem edgeMoment_triangle_kernel (s u v : ℝ) (h : s+u+v=1) :
    s^2+2*(u-v)^2-1/2 =
      (s^2+u^2-4*s*u)/4 + (s^2+v^2-4*s*v)/4 +
      5*(u^2+v^2-4*u*v)/4 := by
  linear_combination (s+u+v+1)/2 * h

-- d is the missing fraction of the sharp mass. This quantitative bound
-- uses one fixed tilt size, without disintegration or a limiting argument.
theorem edgeMoment_finite_mass_gap (d H : ℝ)
    (hvisible : 1/720 - d/2 ≤ H)
    (htilt : H ≤ 28*(1/40320) + 7*d/(64*(1/40320)^2)) :
    1/300000000000 ≤ d := by
  linarith only [hvisible, htilt]

end
```
