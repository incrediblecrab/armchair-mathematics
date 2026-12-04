```lean
open scoped ENNReal

theorem four_real_coordinate_ball_price
    {m : ℕ} (q : ℝ) (hq : 0 ≤ q)
    (T : Fin m → (ℂ × ℂ) → ℂ × ℂ) (B : Fin m → Set ℂ)
    (hT : ∀ i, MeasurePreserving (T i)
      ((volume : Measure ℂ).prod volume) ((volume : Measure ℂ).prod volume))
    (hrad : ∀ i z, ‖(T i z).1‖^2 + ‖(T i z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2)
    (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ z : ℂ × ℂ, ‖z.1‖^2 + ‖z.2‖^2 ≤ q →
      ∃ i, (T i z).1 ∈ B i) :
    ENNReal.ofReal (Real.pi * q) ≤ ∑ i, volume (B i) := by
  classical
  let D (t : ℝ) := {x : ℂ | ‖x‖^2 ≤ t}
  have mD (t : ℝ) : MeasurableSet (D t) := by
    apply measurableSet_le <;> fun_prop
  have disk (t : ℝ) : volume (D t) = ENNReal.ofReal (Real.pi * max t 0) := by
    by_cases ht : 0 ≤ t
    · have he : D t = Metric.closedBall (0 : ℂ) (Real.sqrt t) := by
        ext x
        rw [Metric.mem_closedBall, dist_zero_right]
        change (‖x‖^2 ≤ t) ↔ _
        constructor <;> intro H
        · exact le_of_not_gt fun hn => by
            nlinarith only [H, Real.sq_sqrt ht,
              mul_self_lt_mul_self (Real.sqrt_nonneg t) hn]
        · nlinarith only [pow_le_pow_left₀ (norm_nonneg x) H 2, Real.sq_sqrt ht]
      have hf : volume (Metric.closedBall (0 : ℂ) (Real.sqrt t)) ≠ ⊤ :=
        (isCompact_closedBall _ _).measure_lt_top.ne
      rw [he, max_eq_left ht, ← ENNReal.ofReal_toReal hf]
      congr 1
      rw [Complex.volume_closedBall]
      simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Real.sq_sqrt ht,
        Real.sqrt_nonneg, mul_comm]
    · have he : D t = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact ht ((sq_nonneg ‖x‖).trans hx)
      simp [he, max_eq_right (le_of_not_ge ht)]
  let μ : Measure (ℂ × ℂ) := (volume : Measure ℂ).prod volume
  have inner_price (s : ℝ) (hs : 0 ≤ s) (hsq : s < q) :
      ENNReal.ofReal (Real.pi * s) ≤ ∑ i, volume (B i) := by
    let d := ENNReal.ofReal (Real.pi * (q-s))
    let S := {z : ℂ × ℂ | s < ‖z.1‖^2 + ‖z.2‖^2 ∧ ‖z.1‖^2 + ‖z.2‖^2 ≤ q}
    have mr : Measurable (fun z : ℂ × ℂ => ‖z.1‖^2 + ‖z.2‖^2) := by fun_prop
    have mS : MeasurableSet S :=
      (measurableSet_lt measurable_const mr).inter (measurableSet_le mr measurable_const)
    have fiber (x : ℂ) :
        volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal
          (Real.pi * (max (q-‖x‖^2) 0 - max (s-‖x‖^2) 0)) := by
      have he : Prod.mk x ⁻¹' S = D (q-‖x‖^2) \ D (s-‖x‖^2) := by
        ext y
        change (s < ‖x‖^2 + ‖y‖^2 ∧ ‖x‖^2 + ‖y‖^2 ≤ q) ↔
          (‖y‖^2 ≤ q-‖x‖^2 ∧ ¬ ‖y‖^2 ≤ s-‖x‖^2)
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      have hsub : D (s-‖x‖^2) ⊆ D (q-‖x‖^2) := fun _ hy =>
        hy.trans (sub_le_sub_right hsq.le _)
      have hf : volume (D (s-‖x‖^2)) ≠ ⊤ := by rw [disk]; exact ENNReal.ofReal_ne_top
      rw [he, measure_sdiff hsub (mD _).nullMeasurableSet hf, disk, disk, mul_sub]
      symm
      apply ENNReal.ofReal_sub
      exact mul_nonneg Real.pi_pos.le (le_max_right _ _)
    have upper (x : ℂ) : volume (Prod.mk x ⁻¹' S) ≤ d := by
      rw [fiber]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      simp only [max_def]
      split_ifs <;> linarith
    have full (x : ℂ) (hx : x ∈ D s) : volume (Prod.mk x ⁻¹' S) = d := by
      change ‖x‖^2 ≤ s at hx
      rw [fiber, max_eq_left (sub_nonneg.mpr (hx.trans hsq.le)),
        max_eq_left (sub_nonneg.mpr hx)]
      dsimp only [d]
      congr 2
      ring
    have ind (C : Set ℂ) (hC : MeasurableSet C) :
        (∫⁻ x : ℂ, C.indicator (fun _ => d) x) = volume C * d := by
      rw [lintegral_indicator hC]
      simp [mul_comm]
    have lower : volume (D s) * d ≤ μ S := by
      rw [← ind _ (mD s)]
      change _ ≤ (volume.prod volume) S
      rw [Measure.prod_apply mS]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ D s
      · rw [Set.indicator_of_mem hx]
        exact (full x hx).symm.le
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
    let cut (i : Fin m) := S ∩ Prod.fst ⁻¹' B i
    have mc (i : Fin m) : MeasurableSet (cut i) := mS.inter (measurable_fst (hB i))
    have cap (i : Fin m) : μ (cut i) ≤ volume (B i) * d := by
      rw [← ind _ (hB i)]
      change (volume.prod volume) (cut i) ≤ _
      rw [Measure.prod_apply (mc i)]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B i
      · rw [Set.indicator_of_mem hx]
        exact (measure_mono (show Prod.mk x ⁻¹' cut i ⊆ Prod.mk x ⁻¹' S from
          fun _ hy => hy.1)).trans (upper x)
      · rw [Set.indicator_of_notMem hx]
        have he : Prod.mk x ⁻¹' cut i = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hx hy.2
        change volume (Prod.mk x ⁻¹' cut i) ≤ 0
        rw [he, measure_empty]
    have paid : μ S ≤ (∑ i, volume (B i)) * d := by
      calc
        μ S ≤ μ (⋃ i, T i ⁻¹' cut i) := by
          apply measure_mono
          intro z hz
          obtain ⟨i,hi⟩ := hcover z hz.2
          refine Set.mem_iUnion.mpr ⟨i, ?_, hi⟩
          change s < ‖(T i z).1‖^2 + ‖(T i z).2‖^2 ∧
            ‖(T i z).1‖^2 + ‖(T i z).2‖^2 ≤ q
          rw [hrad i z]
          exact hz
        _ ≤ ∑ i, μ (T i ⁻¹' cut i) := by
          simpa only [tsum_fintype] using
            (measure_iUnion_le (μ := μ) fun i => T i ⁻¹' cut i)
        _ ≤ ∑ i, volume (B i) * d := by
          apply Finset.sum_le_sum
          intro i _
          have he : Measure.map (T i) μ = μ := (hT i).map_eq
          rw [← Measure.map_apply (hT i).measurable (mc i), he]
          exact cap i
        _ = _ := (Finset.sum_mul ..).symm
    rw [disk, max_eq_left hs] at lower
    have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sub_pos.mpr hsq))).ne'
    have hdf : d ≠ ⊤ := ENNReal.ofReal_ne_top
    have cancel (a : ℝ≥0∞) : a * d * d⁻¹ = a := by
      rw [mul_assoc, ENNReal.mul_inv_cancel hd hdf, mul_one]
    calc
      _ = ENNReal.ofReal (Real.pi * s) * d * d⁻¹ := (cancel _).symm
      _ ≤ ((∑ i, volume (B i)) * d) * d⁻¹ :=
        mul_le_mul_of_nonneg_right (lower.trans paid) bot_le
      _ = _ := cancel _
  by_contra! hbad
  have hf : (∑ i, volume (B i)) ≠ ⊤ := ne_top_of_lt (hbad.trans_le le_top)
  let v := (∑ i, volume (B i)).toReal
  have hv : v < Real.pi * q := by
    simpa only [v, ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hq)] using
      (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).2 hbad
  have hdiv : v / Real.pi < q := (div_lt_iff₀ Real.pi_pos).2 (by linarith only [hv])
  obtain ⟨s,h₁,h₂⟩ := exists_between hdiv
  have hs : 0 ≤ s := (div_nonneg (show 0 ≤ v from ENNReal.toReal_nonneg) Real.pi_pos.le).trans h₁.le
  have H := ENNReal.toReal_mono hf (inner_price s hs h₂)
  rw [ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hs)] at H
  change Real.pi * s ≤ v at H
  linarith only [H, (div_lt_iff₀ Real.pi_pos).1 h₁]

/-- A spatial reflection extended by the identity on the fourth coordinate
is still an involution. Its Jacobian need not be computed in a chosen frame. -/
theorem four_real_involution_preserves
    (T : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) (hinv : ∀ z, T (T z) = z) :
    MeasurePreserving T ((volume : Measure ℂ).prod volume)
      ((volume : Measure ℂ).prod volume) := by
  let μ : Measure (ℂ × ℂ) := (volume : Measure ℂ).prod volume
  have hcomp : T.comp T = LinearMap.id := LinearMap.ext hinv
  have hp : T.det * T.det = 1 := by rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have he : (T.det - 1) * (T.det + 1) = 0 := by nlinarith only [hp]
  have hd : T.det = 1 ∨ T.det = -1 := by
    rcases mul_eq_zero.mp he with H | H
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  change MeasurePreserving T μ μ
  haveI : μ.IsAddHaarMeasure := by dsimp only [μ]; infer_instance
  refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_addHaar_eq_smul_addHaar]
  all_goals rcases hd with hd | hd <;> simp [hd]

/-- Pulling a physical cylinder base back through any isometric planar
chart never charges more than its specified Hausdorff area. -/
theorem four_real_chart_base_price (e : ℂ → Space) (he : Isometry e) (B : Set Space) :
    volume (e ⁻¹' B) ≤ Measure.euclideanHausdorffMeasure 2 B := by
  have hd : Module.finrank ℝ ℂ = 2 := by simp
  have hv : (Measure.euclideanHausdorffMeasure 2 : Measure ℂ) = volume := by
    rw [← hd]
    first | solve_by_elim | exact?
  have himg (s : Set ℂ) :
      Measure.euclideanHausdorffMeasure 2 (e '' s) =
        Measure.euclideanHausdorffMeasure 2 s := by
    first
    | solve_by_elim
    | solve | simp [Measure.euclideanHausdorffMeasure, he.hausdorffMeasure_image]
    | unfold Measure.euclideanHausdorffMeasure
      simp only [Measure.smul_apply]
      congr 1
      exact?
  calc
    volume (e ⁻¹' B) = Measure.euclideanHausdorffMeasure 2 (e ⁻¹' B) := by rw [hv]
    _ = Measure.euclideanHausdorffMeasure 2 (e '' (e ⁻¹' B)) := (himg _).symm
    _ ≤ _ := measure_mono (Set.image_preimage_subset e B)
```
