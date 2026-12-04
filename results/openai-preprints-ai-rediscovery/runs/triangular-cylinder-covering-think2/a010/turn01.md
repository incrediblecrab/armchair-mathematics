```lean
open scoped ENNReal

private theorem collarNet_double_projection
    {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {δ R ρ : ℝ} (huv : ‖u - v‖ ≤ δ) (hδ : δ < 1)
    (hfit : R * δ ≤ ρ * (1 - δ)) (hρ : 0 ≤ ρ)
    {S T : Set Space} (hR : ∀ z ∈ S, ‖z‖ ≤ R)
    (hpad : ∀ z ∈ S, ∀ e : Space, ‖e‖ ≤ ρ → z + e ∈ T) :
    projection v '' S ⊆ projection v '' (projection u '' T) := by
  have hd : 0 ≤ δ := (norm_nonneg _).trans huv
  have hc : |inner ℝ u (u - v)| ≤ δ := by
    calc
      _ ≤ ‖u‖ * ‖u - v‖ := abs_real_inner_le_norm _ _
      _ ≤ δ := by simpa only [hu, one_mul] using huv
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hu] at hc
  have hden : 1 - δ ≤ inner ℝ u v := by linarith only [(abs_le.mp hc).2]
  have hp : 0 < inner ℝ u v := by linarith
  rintro _ ⟨z, hz, rfl⟩
  let t := inner ℝ u z / inner ℝ u v
  have ht : t * inner ℝ u v = inner ℝ u z := div_mul_cancel₀ _ hp.ne'
  have hnum : |inner ℝ u z| ≤ R := by
    calc
      _ ≤ ‖u‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ R := by simpa only [hu, one_mul] using hR z hz
  have he : ‖t • (u - v)‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |t| * δ := mul_le_mul_of_nonneg_left huv (abs_nonneg _)
      _ ≤ ρ := by
        dsimp only [t]
        rw [abs_div, abs_of_pos hp, div_mul_eq_mul_div, div_le_iff₀ hp]
        exact ((mul_le_mul_of_nonneg_right hnum hd).trans hfit).trans
          (mul_le_mul_of_nonneg_left hden hρ)
  have hi : inner ℝ u (z + t • (u - v)) = t := by
    rw [inner_add_right, real_inner_smul_right, inner_sub_right,
      real_inner_self_eq_norm_sq, hu]
    linarith only [ht]
  have hj : inner ℝ v (z - t • v) = inner ℝ v z - t := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  refine ⟨z - t • v, ⟨z + t • (u - v), hpad z hz _ he, ?_⟩, ?_⟩
  · simp only [projection, hi]
    module
  · simp only [projection, hj]
    module

private theorem collarNet_projection_contraction (u : Space) (hu : ‖u‖ = 1)
    (S : Set Space) :
    Measure.euclideanHausdorffMeasure 2 (projection u '' S) ≤
      Measure.euclideanHausdorffMeasure 2 S := by
  have hf : LipschitzWith 1 (projection u) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have he : projection u x - projection u y =
        (x - y) - (inner ℝ u (x - y)) • u := by
      simp only [projection, inner_sub_right]
      module
    rw [he]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one,
      sq_abs, real_inner_smul_right]
    have hcomm : inner ℝ (x - y) u = inner ℝ u (x - y) := by apply real_inner_comm
    rw [hcomm]
    nlinarith only [sq_nonneg (inner ℝ u (x - y))]
  have hd : (0 : ℝ) ≤ 2 := by norm_num
  have hf' : LipschitzOnWith 1 (projection u) S := hf.lipschitzOnWith
  have hH : Measure.hausdorffMeasure 2 (projection u '' S) ≤
      Measure.hausdorffMeasure 2 S := by
    first
    | simpa using hf.hausdorffMeasure_image_le hd S
    | simpa using hf.hausdorffMeasure_image_le S hd
    | simpa using hf'.hausdorffMeasure_image_le hd
    | simpa using hf.hausdorffMeasure_image_le (d := 2) S
    | simpa using hf'.hausdorffMeasure_image_le (d := 2)
    | have H : Measure.hausdorffMeasure 2 (projection u '' S) ≤
          (1 : ℝ≥0∞) ^ (2 : ℝ) * Measure.hausdorffMeasure 2 S := by exact?
      simpa using H
    | exact?
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr <;> exact hH

/-- A finite shadow test for a proposed strict counterexample. The lower tests use
an inner set with a collar; the outer tests only need finiteness. No brightness
formula for the body or for directions between the sampled axes is required. -/
theorem notP_of_collar_shadow_net
    {K L : Set Space} (hK : IsConvexBody K)
    {m n : ℕ} (c : Fin m → Cylinder) (hc : Covers K c)
    (v : Fin (n + 1) → Space) (hv : ∀ i, ‖v i‖ = 1)
    {R ρ δ A : ℝ} (hρ : 0 ≤ ρ) (hδ : δ < 1)
    (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (hpad : ∀ z ∈ L, ∀ e : Space, ‖e‖ ≤ ρ → z + e ∈ K)
    (hnet : ∀ u : Space, ‖u‖ = 1 → ∃ i, ‖u - v i‖ ≤ δ)
    (hfit : R * δ ≤ ρ * (1 - δ))
    (hfin : ∀ i, Measure.euclideanHausdorffMeasure 2
      (projection (v i) '' Metric.closedBall (0 : Space) (R + ρ)) ≠ ⊤)
    (hA : ∀ i, A ≤ shadowArea L (v i))
    (hcheap : 2 * totalArea c < A) : ¬ P := by
  have hL : ∀ z ∈ L, ‖z‖ ≤ R := by
    intro z hz
    apply hR
    simpa only [add_zero] using hpad z hz 0 (by simpa only [norm_zero] using hρ)
  have hmin : A ≤ minShadowArea K := by
    apply le_csInf
    · exact ⟨_, v 0, hv 0, rfl⟩
    · rintro a ⟨u, hu, rfl⟩
      obtain ⟨i, hi⟩ := hnet u hu
      have hsmall := collarNet_double_projection hu (hv i) hi hδ hfit hρ hL hpad
      have hlo := (measure_mono (μ := Measure.euclideanHausdorffMeasure 2) hsmall).trans
        (collarNet_projection_contraction (v i) (hv i) (projection u '' K))
      have hi' : ‖v i - u‖ ≤ δ := by rw [norm_sub_rev]; exact hi
      have hlarge : projection u '' K ⊆ projection u ''
          (projection (v i) '' Metric.closedBall (0 : Space) (R + ρ)) := by
        apply collarNet_double_projection (hv i) hu hi' hδ hfit hρ hR
        intro z hz e he
        change dist (z + e) 0 ≤ R + ρ
        rw [dist_zero_right]
        exact (norm_add_le _ _).trans (add_le_add (hR z hz) he)
      have hhi := (measure_mono (μ := Measure.euclideanHausdorffMeasure 2) hlarge).trans
        (collarNet_projection_contraction u hu _)
      exact (hA i).trans (ENNReal.toReal_mono (ne_top_of_le_ne_top (hfin i) hhi) hlo)
  intro hP
  linarith only [hP K hK m c hc, hmin, hcheap]
```
