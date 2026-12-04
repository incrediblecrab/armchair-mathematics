```lean
theorem buffered_shadow_net_lift
    {S T : Set Space} {R δ : ℝ} (hR : 0 ≤ R) (hδ : δ ≤ 1)
    (hbound : ∀ z ∈ S, ‖z‖ ≤ R)
    (hbuffer : ∀ z ∈ S, ∀ e : Space, ‖e‖ ≤ 2 * R * δ → z + e ∈ T)
    {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u-v‖ ≤ δ) :
    projection v '' S ⊆ projection v '' (projection u '' T) := by
  rintro _ ⟨z, hz, rfl⟩
  have hnorm := norm_sub_sq_real u v
  rw [hu, hv] at hnorm
  have hs := pow_le_pow_left₀ (norm_nonneg _) (huv.trans hδ) 2
  have hhalf : 1 / 2 ≤ inner ℝ u v := by nlinarith only [hnorm, hs]
  have hpos : 0 < inner ℝ u v := by linarith
  let k := inner ℝ u z / inner ℝ u v
  have hkdot : k * inner ℝ u v = inner ℝ u z := div_mul_cancel₀ _ hpos.ne'
  have hz' : |inner ℝ u z| ≤ R := by
    calc
      _ ≤ ‖u‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ R := by simpa only [hu, one_mul] using hbound z hz
  have hk : |k| ≤ 2 * R := by
    dsimp only [k]
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    nlinarith only [hz', mul_nonneg hR (sub_nonneg.mpr hhalf)]
  let e := k • (u-v)
  have he : ‖e‖ ≤ 2 * R * δ := by
    change ‖k • (u-v)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hk huv (norm_nonneg _) (by positivity)
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hinner : inner ℝ u (z + e) = k := by
    dsimp only [e]
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, huu]
    linarith only [hkdot]
  have hlift : projection u (z + e) = z - k • v := by
    rw [projection, hinner]
    dsimp only [e]
    module
  refine ⟨_, ⟨z + e, hbuffer z hz e he, rfl⟩, ?_⟩
  rw [hlift]
  simp only [projection, inner_sub_right, real_inner_smul_right, hvv, mul_one, sub_smul]
  abel

theorem shadow_net_projection_measure_le (u : Space) (hu : ‖u‖ = 1) (S : Set Space) :
    Measure.euclideanHausdorffMeasure 2 (projection u '' S) ≤
      Measure.euclideanHausdorffMeasure 2 S := by
  have contract (z : Space) : ‖projection u z‖ ≤ ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have he : inner ℝ z u = inner ℝ u z := by apply real_inner_comm
    rw [projection, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one,
      sq_abs, real_inner_smul_right, he]
    nlinarith only [sq_nonneg (inner ℝ u z)]
  have hL : LipschitzWith 1 (projection u) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : projection u x - projection u y = projection u (x-y) := by
      simp only [projection, inner_sub_right, sub_smul]
      abel
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, he] using contract (x-y)
  have H : Measure.hausdorffMeasure (2 : ℝ) (projection u '' S) ≤
      (1 : ℝ≥0∞) ^ (2 : ℝ) * Measure.hausdorffMeasure (2 : ℝ) S := by
    first
    | apply hL.hausdorffMeasure_image_le <;> norm_num
    | apply hL.lipschitzOnWith.hausdorffMeasure_image_le <;> norm_num
    | exact?
  have H' : Measure.hausdorffMeasure (2 : ℝ) (projection u '' S) ≤
      Measure.hausdorffMeasure (2 : ℝ) S := by simpa using H
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply, Nat.cast_ofNat]
  first
  | exact smul_le_smul_left' H' _
  | exact smul_le_smul_of_nonneg_left H' (zero_le _)
  | exact mul_le_mul_left' H' _
  | (gcongr 1 <;> simpa using H')
  | (gcongr 2 <;> simpa using H')
  | (grw [H'] <;> rfl)
  | obtain ⟨d, hd⟩ := exists_add_of_le H'
    simpa [hd, smul_add, mul_add, add_mul]

theorem notP_of_buffered_finite_shadow_test
    {K S T : Set Space} (hK : IsConvexBody K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) {R δ A : ℝ} (hR : 0 ≤ R) (hδ : δ ≤ 1)
    (hSbound : ∀ z ∈ S, ‖z‖ ≤ R) (hKbound : ∀ z ∈ K, ‖z‖ ≤ R)
    (hSK : ∀ z ∈ S, ∀ e : Space, ‖e‖ ≤ 2 * R * δ → z + e ∈ K)
    (hKT : ∀ z ∈ K, ∀ e : Space, ‖e‖ ≤ 2 * R * δ → z + e ∈ T)
    {n : ℕ} (v : Fin n → Space) (j₀ : Fin n) (hv : ∀ j, ‖v j‖ = 1)
    (hnet : ∀ u : Space, ‖u‖ = 1 → ∃ j, ‖u - v j‖ ≤ δ)
    (hfinite : ∀ j, Measure.euclideanHausdorffMeasure 2 (projection (v j) '' T) ≠ ⊤)
    (hlarge : ∀ j, A ≤ shadowArea S (v j)) (hcheap : totalArea c < A / 2) :
    ¬ P := by
  intro hP
  let μ : Measure Space := Measure.euclideanHausdorffMeasure 2
  have hmin : A ≤ minShadowArea K := by
    unfold minShadowArea
    refine le_csInf ⟨shadowArea K (v j₀), v j₀, hv j₀, rfl⟩ ?_
    rintro a ⟨u, hu, rfl⟩
    obtain ⟨j, hj⟩ := hnet u hu
    have hj' : ‖v j - u‖ ≤ δ := (norm_sub_rev (v j) u).le.trans hj
    have hlow : μ (projection (v j) '' S) ≤ μ (projection u '' K) := calc
      _ ≤ μ (projection (v j) '' (projection u '' K)) :=
        measure_mono (buffered_shadow_net_lift hR hδ hSbound hSK hu (hv j) hj)
      _ ≤ _ := shadow_net_projection_measure_le _ (hv j) _
    have hhigh : μ (projection u '' K) ≤ μ (projection (v j) '' T) := calc
      _ ≤ μ (projection u '' (projection (v j) '' T)) :=
        measure_mono (buffered_shadow_net_lift hR hδ hKbound hKT (hv j) hu hj')
      _ ≤ _ := shadow_net_projection_measure_le _ hu _
    exact (hlarge j).trans (ENNReal.toReal_mono (ne_top_of_le_ne_top (hfinite j) hhigh) hlow)
  have h := hP K hK m c hc
  linarith

theorem shadow_net_wall_offsets {N : ℕ} (L : Fin N → Space →L[ℝ] ℝ) (b : Fin N → ℝ)
    (t ρ : ℝ) (z e : Space) (hz : ∀ j, L j z ≤ b j + t * ‖L j‖)
    (he : ‖e‖ ≤ ρ) : ∀ j, L j (z + e) ≤ b j + (t + ρ) * ‖L j‖ := by
  intro j
  have hop : |L j e| ≤ ‖L j‖ * ‖e‖ := by
    simpa only [Real.norm_eq_abs] using (L j).le_opNorm e
  rw [map_add]
  linarith only [hz j, (le_abs_self (L j e)).trans hop,
    mul_le_mul_of_nonneg_left he (norm_nonneg (L j))]
```
