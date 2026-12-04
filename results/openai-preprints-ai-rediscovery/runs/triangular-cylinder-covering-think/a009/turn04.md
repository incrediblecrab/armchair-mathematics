```lean
namespace ObliqueTriangle

def domain : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

def patch (o a b : Space) : Set Space :=
  (fun p : ℝ × ℝ => o + p.1 • a + p.2 • b) '' domain

def planar (L s H : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.2 * H, p.1 * L + p.2 * s)) '' domain

def det (a b u : Space) : ℝ :=
  (a 1*b 2-a 2*b 1)*u 0 + (a 2*b 0-a 0*b 2)*u 1 +
    (a 0*b 1-a 1*b 0)*u 2

private theorem compact_domain : IsCompact domain := by
  have hc : IsClosed domain :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hb : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  apply hb.of_isClosed_subset hc
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x+y ≤ 1 at hxy
  exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

private theorem compact_patch (o a b : Space) : IsCompact (patch o a b) :=
  compact_domain.image (show Continuous (fun p : ℝ × ℝ => o+p.1 • a+p.2 • b) by fun_prop)

private theorem planar_eq (L s H : ℝ) (hL : 0 < L) (hH : 0 < H) :
    planar L s H = {p : ℝ × ℝ | p.1 ∈ Icc 0 H ∧
      p.2 ∈ Icc (p.1/H*s) (p.1/H*s + (1-p.1/H)*L)} := by
  ext p
  constructor
  · rintro ⟨⟨a,b⟩, hp, rfl⟩
    obtain ⟨ha,hb,hab⟩ : 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 := hp
    have he : b*H/H = b := by field_simp
    change b*H ∈ Icc 0 H ∧ a*L+b*s ∈ Icc (b*H/H*s) (b*H/H*s+(1-b*H/H)*L)
    rw [he]
    exact ⟨⟨mul_nonneg hb hH.le, by nlinarith only
      [mul_nonneg (show 0 ≤ 1-b by linarith) hH.le]⟩,
      ⟨by linarith only [mul_nonneg ha hL.le],
       by nlinarith only [mul_nonneg (sub_nonneg.mpr hab) hL.le]⟩⟩
  · rintro ⟨hy,hx⟩
    let b := p.1/H
    let a := (p.2-b*s)/L
    have hb : 0 ≤ b := div_nonneg hy.1 hH.le
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.1) hL.le
    have hh : p.2 ≤ b*s+(1-b)*L := hx.2
    have hab : a ≤ 1-b := (div_le_iff₀ hL).mpr (by linarith only [hh])
    have he₁ : b*H = p.1 := div_mul_cancel₀ _ hH.ne'
    have he₂ : a*L = p.2-b*s := div_mul_cancel₀ _ hL.ne'
    refine ⟨(a,b), ⟨ha,hb,by change a+b ≤ 1; linarith⟩, Prod.ext ?_ ?_⟩
    · exact he₁
    · change a*L+b*s=p.2
      rw [he₂]
      ring

theorem planar_volume (L s H : ℝ) (hL : 0 < L) (hH : 0 < H) :
    volume (planar L s H) = ENNReal.ofReal (L*H/2) := by
  let f (y : ℝ) := (1-y/H)*L
  let S := {p : ℝ × ℝ | p.1 ∈ Icc 0 H ∧ p.2 ∈ Icc (p.1/H*s) (p.1/H*s+f p.1)}
  have hS : MeasurableSet S := by
    apply MeasurableSet.inter (measurable_fst measurableSet_Icc)
    exact (measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by dsimp only [f]; fun_prop))
  have fiber (y : ℝ) : volume (Prod.mk y ⁻¹' S) =
      (Icc 0 H).indicator (fun t => ENNReal.ofReal (f t)) y := by
    by_cases hy : y ∈ Icc 0 H
    · have he : Prod.mk y ⁻¹' S = Icc (y/H*s) (y/H*s+f y) := by
        ext t
        simp [S,hy]
      rw [he, Real.volume_Icc, indicator_of_mem hy]
      congr 1
      ring
    · have he : Prod.mk y ⁻¹' S = ∅ := by
        ext t
        simp [S,hy]
      simp [he,hy]
  have hcont : Continuous f := by dsimp only [f]; fun_prop
  have hfi : Integrable f (volume.restrict (Icc 0 H)) := hcont.continuousOn.integrableOn_Icc
  have hpos : ∀ᵐ y ∂(volume.restrict (Icc 0 H)), 0 ≤ f y := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc (a := (0 : ℝ)) (b := H))] with y hy
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one hH).mpr hy.2)) hL.le
  have hi : (∫ y in Icc 0 H, f y) = L*H/2 := by
    have he : f = fun y : ℝ => L-(L/H)*y^1 := by
      funext y
      dsimp only [f]
      ring
    rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hH.le,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((show Continuous (fun y : ℝ => (L/H)*y^1) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num [smul_eq_mul] <;> field_simp [hH.ne'] <;> ring
  rw [planar_eq L s H hL hH]
  change volume S = _
  calc
    volume S = ∫⁻ y : ℝ, volume (Prod.mk y ⁻¹' S) := Measure.prod_apply hS
    _ = ∫⁻ y : ℝ, (Icc 0 H).indicator (fun t => ENNReal.ofReal (f t)) y := by
      simp_rw [fiber]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc,
        ← ofReal_integral_eq_lintegral_ofReal hfi hpos, hi]

private theorem inner_coords (x y : Space) :
    inner ℝ x y = x 0*y 0+x 1*y 1+x 2*y 2 := by
  change (∑ i : Fin 3, inner ℝ (x i) (y i)) = _
  simp [Fin.sum_univ_succ,Real.inner_apply] <;> ring

private theorem gram (a b u : Space) :
    (det a b u)^2 =
      (‖a‖^2*‖b‖^2-(inner ℝ a b)^2)*‖u‖^2 +
      2*(inner ℝ a b)*(inner ℝ u a)*(inner ℝ u b) -
      ‖a‖^2*(inner ℝ u b)^2 - ‖b‖^2*(inner ℝ u a)^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_coords, det]
  ring

private theorem norm_specs (v : Space) (hv : 0 < ‖v‖) :
    ‖‖v‖⁻¹ • v‖ = 1 ∧ ‖v‖ • (‖v‖⁻¹ • v) = v := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  · rw [smul_smul,mul_inv_cancel₀ hv.ne',one_smul]

private theorem proj_orth (u z : Space) (hu : ‖u‖ = 1) :
    inner ℝ u (projection u z) = 0 := by
  simp [projection,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]

private theorem proj_affine (u o a b : Space) (α β : ℝ) :
    projection u (o+α • a+β • b) =
      projection u o+α • projection u a+β • projection u b := by
  simp only [projection,inner_add_right,real_inner_smul_right]
  module

/-- An explicit orthonormal chart of a projected triangle, including its
planar Lebesgue area. Reversing the two edges selects the positive orientation. -/
theorem projected_triangle_chart (o a b u : Space) (hu : ‖u‖ = 1)
    (hd : 0 < det a b u) :
    ∃ (e f : Space) (S : Set (ℝ × ℝ)), ‖e‖ = 1 ∧ ‖f‖ = 1 ∧
      inner ℝ e f = 0 ∧ IsCompact S ∧ volume S = ENNReal.ofReal (det a b u/2) ∧
      projection u '' patch o a b =
        (fun p : ℝ × ℝ => projection u o + p.2 • e + p.1 • f) '' S := by
  let v := projection u a
  let w := projection u b
  let L := ‖v‖
  have ev (z : Space) (i : Fin 3) :
      projection u z i = z i - inner ℝ u z * u i := rfl
  have dp : det v w u = det a b u := by
    simp only [det,v,w,ev]
    ring
  have hL : 0 < L := by
    apply norm_pos_iff.mpr
    intro hv
    have hz : det (0 : Space) w u = 0 := by simp [det]
    rw [hv] at dp
    exact hd.ne' (dp.symm.trans hz)
  have hg : (det a b u)^2 = ‖v‖^2*‖w‖^2-(inner ℝ v w)^2 := by
    have h := gram v w u
    rw [dp, (show inner ℝ u v = 0 from proj_orth u a hu),
      (show inner ℝ u w = 0 from proj_orth u b hu), hu] at h
    simpa using h
  let e := L⁻¹ • v
  obtain ⟨he,hve⟩ : ‖e‖ = 1 ∧ L • e = v := norm_specs v hL
  let s := inner ℝ e w
  let t := w - s • e
  have hwe : inner ℝ w e = s := real_inner_comm _ _
  have hvw : inner ℝ v w = L*s := by
    calc
      _ = inner ℝ (L • e) w := congrArg (fun z : Space => inner ℝ z w) hve.symm
      _ = _ := by simp only [real_inner_smul_left,s]
  have her : inner ℝ e t = 0 := by
    simp [t,s,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
  have ht2 : ‖t‖^2 = ‖w‖^2-s^2 := by
    change ‖w-s • e‖^2 = _
    simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs,
      real_inner_smul_right,real_inner_smul_left,hwe]
    dsimp only [s]
    ring
  have hh : L*‖t‖ = det a b u := by
    have hs : (L*‖t‖)^2 = (det a b u)^2 := by
      rw [mul_pow,ht2,hg,hvw]
      dsimp only [L]
      ring
    calc
      _ = Real.sqrt ((L*‖t‖)^2) := (Real.sqrt_sq (mul_nonneg hL.le (norm_nonneg _))).symm
      _ = _ := by rw [hs, Real.sqrt_sq hd.le]
  have ht : 0 < ‖t‖ := by
    by_contra! hn
    linarith only [mul_nonpos_of_nonneg_of_nonpos hL.le hn, hh, hd]
  let f := ‖t‖⁻¹ • t
  obtain ⟨hf,htf⟩ : ‖f‖ = 1 ∧ ‖t‖ • f = t := norm_specs t ht
  have hef : inner ℝ e f = 0 := by simp [f,real_inner_smul_right,her]
  have hw : w = s • e + ‖t‖ • f := by rw [htf]; dsimp only [t]; abel
  refine ⟨e, f, planar L s ‖t‖, he, hf, hef, ?_, ?_, ?_⟩
  · exact compact_domain.image (show Continuous
      (fun p : ℝ × ℝ => (p.2*‖t‖,p.1*L+p.2*s)) by fun_prop)
  · rw [planar_volume L s ‖t‖ hL ht,hh]
  · unfold patch planar
    rw [Set.image_image,Set.image_image]
    apply Set.image_congr
    intro p _
    change projection u (o+p.1 • a+p.2 • b) =
      projection u o+(p.1*L+p.2*s) • e+(p.2*‖t‖) • f
    rw [proj_affine]
    change projection u o+p.1 • v+p.2 • w = _
    rw [← hve,hw]
    module

def PlaneChartLaw : Prop :=
  ∀ (z e f : Space), ‖e‖ = 1 → ‖f‖ = 1 → inner ℝ e f = 0 →
    ∀ S : Set (ℝ × ℝ), IsCompact S →
      Measure.euclideanHausdorffMeasure 2
        ((fun p : ℝ × ℝ => z+p.2 • e+p.1 • f) '' S) = volume S

theorem projected_triangle_measure (hchart : PlaneChartLaw)
    (o a b u : Space) (hu : ‖u‖ = 1) (hd : 0 < det a b u) :
    Measure.euclideanHausdorffMeasure 2 (projection u '' patch o a b) =
      ENNReal.ofReal (det a b u/2) := by
  obtain ⟨e,f,S,he,hf,hef,hS,hs,him⟩ := projected_triangle_chart o a b u hu hd
  rw [him,hchart _ _ _ he hf hef S hS,hs]

noncomputable def cylinder (hchart : PlaneChartLaw)
    (o a b u : Space) (hu : ‖u‖ = 1) (hd : 0 < det a b u) : Cylinder where
  axis := u
  base := projection u '' patch o a b
  unit_axis := hu
  perpendicular := by
    rintro _ ⟨z,_,rfl⟩
    exact proj_orth u z hu
  measurable := ((compact_patch o a b).image
    (show Continuous (projection u) by unfold projection; fun_prop)).measurableSet
  finite_area := by
    rw [projected_triangle_measure hchart o a b u hu hd]
    exact ENNReal.ofReal_ne_top

theorem cylinder_cost_and_carrier (hchart : PlaneChartLaw)
    (o a b u : Space) (hu : ‖u‖ = 1) (hd : 0 < det a b u) :
    let c := cylinder hchart o a b u hu hd
    area c.base = det a b u/2 ∧
      (∀ x, x ∈ c.carrier ↔ ∃ z ∈ patch o a b, ∃ r : ℝ, x = z+r • u) := by
  intro c
  constructor
  · change (Measure.euclideanHausdorffMeasure 2 (projection u '' patch o a b)).toReal = _
    rw [projected_triangle_measure hchart o a b u hu hd,
      ENNReal.toReal_ofReal (by positivity)]
  · intro x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,r,hx⟩
      refine ⟨z,hz,r-inner ℝ u z,?_⟩
      change x = projection u z+r • u at hx
      rw [hx]
      unfold projection
      module
    · rintro ⟨z,hz,r,rfl⟩
      refine ⟨projection u z,⟨z,hz,rfl⟩,r+inner ℝ u z,?_⟩
      change z+r • u = projection u z+(r+inner ℝ u z) • u
      unfold projection
      module

end ObliqueTriangle
```
