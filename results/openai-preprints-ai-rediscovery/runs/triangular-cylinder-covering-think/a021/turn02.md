```lean
namespace ShadowNet

private theorem project_smul (v x : Space) (a : ℝ) :
    projection v (a • x) = a • projection v x := by
  simp only [projection, real_inner_smul_right, smul_sub, smul_smul]

private theorem project_along_axis (u z : Space) (hu : ‖u‖ = 1) (q : ℝ) :
    projection u (z - q • u) = projection u z := by
  simp only [projection, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_smul]
  abel

theorem projection_nonexpansive (u : Space) (hu : ‖u‖ = 1) :
    LipschitzWith 1 (projection u) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have he : projection u x - projection u y = projection u (x-y) := by
    unfold projection
    rw [inner_sub_right, sub_smul]
    abel
  rw [he]
  let z := x-y
  change ‖z - inner ℝ u z • u‖ ≤ ‖z‖
  have H := norm_sub_sq_real z (inner ℝ u z • u)
  have hc : inner ℝ z u = inner ℝ u z := by apply real_inner_comm
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
    real_inner_smul_right, hc] at H
  nlinarith only [H, sq_nonneg (inner ℝ u z), norm_nonneg z,
    norm_nonneg (z - inner ℝ u z • u)]

/-- A finite direction search can retain a rigorous lower bound between samples.
The `u`-shadow of the shrunken body fits in the orthogonal image of the
actual `v`-shadow. No facet normals or common triangulation are required. -/
theorem shrunken_shadow_subset_double_projection
    {K : Set Space} (hK : Convex ℝ K)
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hin : Metric.closedBall (0 : Space) r ⊆ K)
    (hout : ∀ z ∈ K, ‖z‖ ≤ R)
    (u v : Space) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {η t : ℝ} (hnear : ‖v-u‖ ≤ η) (hη : η < 1)
    (ht : 0 < t) (ht' : t < 1)
    (hbudget : t*R*η ≤ (1-t)*r*(1-η)) :
    projection u '' ((fun z : Space => t • z) '' K) ⊆
      projection u '' (projection v '' K) := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hsep : 1-η ≤ inner ℝ v u := by
    have H := (le_abs_self (inner ℝ v (v-u))).trans (abs_real_inner_le_norm v (v-u))
    rw [inner_sub_right, hvv, hv, one_mul] at H
    linarith only [H, hnear]
  have hpos : 0 < inner ℝ v u := lt_of_lt_of_le (sub_pos.mpr hη) hsep
  have hden : 0 < 1-t := sub_pos.mpr ht'
  let q := inner ℝ v z / inner ℝ v u
  let w := q • (v-u)
  have hq : q * inner ℝ v u = inner ℝ v z := div_mul_cancel₀ _ hpos.ne'
  have hqR : |q| * inner ℝ v u ≤ R := by
    calc
      _ = |q * inner ℝ v u| := by rw [abs_mul, abs_of_pos hpos]
      _ = |inner ℝ v z| := by rw [hq]
      _ ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ R := by simpa only [hv, one_mul] using hout z hz
  have hw : t * ‖w‖ ≤ (1-t)*r := by
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    calc
      t * ‖w‖ * inner ℝ v u = t * (|q| * inner ℝ v u) * ‖v-u‖ := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs]
        ring
      _ ≤ t * R * ‖v-u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqR ht.le) (norm_nonneg _)
      _ ≤ t * R * η := mul_le_mul_of_nonneg_left hnear (mul_nonneg ht.le hR)
      _ ≤ (1-t)*r*(1-η) := hbudget
      _ ≤ (1-t)*r*inner ℝ v u := mul_le_mul_of_nonneg_left hsep (mul_nonneg hden.le hr)
  have he : (t/(1-t)) • w ∈ K := by
    apply hin
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ht.le hden.le)]
    calc
      t/(1-t) * ‖w‖ = (t*‖w‖)/(1-t) := by ring
      _ ≤ r := (div_le_iff₀ hden).mpr (by linarith only [hw])
  have hy : t • (z+w) ∈ K := by
    have H := hK hz he ht.le hden.le (show t+(1-t)=1 by ring)
    have hcancel : (1-t)*(t/(1-t)) = t := by field_simp
    simpa only [smul_add, smul_smul, hcancel] using H
  have hp : projection v (z+w) = z-q • u := by
    have hinner : inner ℝ v (z+w) = q := by
      dsimp only [w]
      rw [inner_add_right, real_inner_smul_right, inner_sub_right, hvv]
      linarith only [hq]
    change z+w-inner ℝ v (z+w) • v = _
    rw [hinner]
    dsimp only [w]
    rw [smul_sub]
    abel
  refine ⟨_, ⟨_, hy, rfl⟩, ?_⟩
  simp only [project_smul, hp, project_along_axis u z hu q]

end ShadowNet

#find LipschitzWith _ _ → ∀ _, Measure.hausdorffMeasure _ (_ '' _) ≤ _
```
