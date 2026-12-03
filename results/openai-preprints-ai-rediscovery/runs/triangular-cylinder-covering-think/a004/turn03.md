```lean
open scoped ENNReal

theorem triangle_sheet_affine_image_le
    (F : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (w : Fin 2 → ℝ)
    {A B : Set (Fin 2 → ℝ)} (hB : MeasurableSet B)
    (h : ∀ x ∈ A, w + F x ∈ B) :
    ENNReal.ofReal |LinearMap.det F| * volume A ≤ volume B := by
  calc
    _ = volume (F '' A) := by
      symm
      first
      | exact Measure.addHaar_image_linearMap volume F A
      | exact?
    _ ≤ volume ((fun y => w + y) ⁻¹' B) := by
      apply measure_mono
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    _ = volume B := by
      first
      | exact (measurePreserving_add_left volume w).measure_preimage hB.nullMeasurableSet
      | exact (measurePreserving_add_left volume w).measure_preimage hB
      | simp

theorem triangle_sheet_chart_cost {m : ℕ}
    (F : Fin m → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (w : Fin m → Fin 2 → ℝ) (B : Fin m → Set (Fin 2 → ℝ))
    (hB : ∀ i, MeasurableSet (B i))
    (hc : ∀ x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) → x 0 + x 1 ≤ 1 →
      ∃ i, w i + F i x ∈ B i)
    {d : ℝ} (hd : ∀ i, d ≤ |LinearMap.det (F i)|) :
    ENNReal.ofReal d ≤ 2 * ∑ i, volume (B i) := by
  classical
  let Q : Set (Fin 2 → ℝ) := Icc 0 1
  let T := Q ∩ {x : Fin 2 → ℝ | x 0 + x 1 ≤ 1}
  have hT : MeasurableSet T :=
    measurableSet_Icc.inter (measurableSet_le
      ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const)
  have hQ : volume Q = 1 := by simp [Q, Real.volume_Icc_pi]
  let R := (fun x : Fin 2 → ℝ => 1 - x) ⁻¹' T
  have hR : volume R ≤ volume T := by
    let N := (-1 : ℝ) • (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    have H := triangle_sheet_affine_image_le N 1 (A := R) hT (by
      intro x hx
      change 1 - x ∈ T at hx
      simpa [N, sub_eq_add_neg] using hx)
    simpa [N, LinearMap.det_smul, abs_pow] using H
  have hhalf : (1 : ℝ≥0∞) ≤ volume T + volume T := by
    have hsub : Q ⊆ T ∪ R := by
      intro x hx
      by_cases h : x 0 + x 1 ≤ 1
      · exact Or.inl ⟨hx, h⟩
      · right
        change 1 - x ∈ T
        refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_⟩
        · exact sub_nonneg.mpr (hx.2 j)
        · change 1 - x j ≤ 1
          have hj : 0 ≤ x j := hx.1 j
          linarith
        · change (1 - x 0) + (1 - x 1) ≤ 1
          linarith
    calc
      (1 : ℝ≥0∞) = volume Q := hQ.symm
      _ ≤ volume (T ∪ R) := measure_mono hsub
      _ ≤ volume T + volume R := measure_union_le _ _
      _ ≤ _ := add_le_add_left hR _
  let A (i : Fin m) := (fun x => w i + F i x) ⁻¹' B i
  have hpiece (i : Fin m) : ENNReal.ofReal d * volume (A i) ≤ volume (B i) := by
    calc
      _ ≤ ENNReal.ofReal |LinearMap.det (F i)| * volume (A i) := by
        gcongr <;> exact hd i
      _ ≤ _ := triangle_sheet_affine_image_le (F i) (w i) (hB i) (fun _ hx => hx)
  have hsub : T ⊆ ⋃ i, A i := fun x hx =>
    Set.mem_iUnion.mpr (hc x hx.1.1 hx.2)
  have hsum : volume T ≤ ∑ i, volume (A i) :=
    (measure_mono hsub).trans (by
      simpa only [tsum_fintype] using (measure_iUnion_le (μ := volume) A))
  have hcost : ENNReal.ofReal d * volume T ≤ ∑ i, volume (B i) := by
    calc
      _ ≤ ENNReal.ofReal d * (∑ i, volume (A i)) := by gcongr
      _ = ∑ i, ENNReal.ofReal d * volume (A i) := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hpiece i
  calc
    ENNReal.ofReal d = ENNReal.ofReal d * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal d * (volume T + volume T) := by gcongr
    _ = ENNReal.ofReal d * volume T + ENNReal.ofReal d * volume T := mul_add _ _ _
    _ ≤ (∑ i, volume (B i)) + ∑ i, volume (B i) := add_le_add hcost hcost
    _ = _ := (two_mul _).symm

theorem triangle_sheet_isometric_area
    (e : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure.euclideanHausdorffMeasure 2 (e '' s) =
      Measure.euclideanHausdorffMeasure 2 s := by
  first
  | exact e.isometry.euclideanHausdorffMeasure_image _ _
  | exact e.isometry.euclideanHausdorffMeasure_image _ 
  | unfold Measure.euclideanHausdorffMeasure
    simp only [Measure.smul_apply]
    congr 1 <;> first
      | exact e.isometry.hausdorffMeasure_image _ _
      | exact e.isometry.hausdorffMeasure_image _
      | exact?
  | unfold Measure.euclideanHausdorffMeasure
    trace_state
    exact?

theorem triangle_sheet_plane_volume :
    (Measure.euclideanHausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2))) =
      volume := by
  first
  | simpa using Measure.euclideanHausdorffMeasure_eq_volume (EuclideanSpace ℝ (Fin 2))
  | exact?
  | symm; exact?
  | unfold Measure.euclideanHausdorffMeasure
    trace_state
    first | exact? | symm; exact?

theorem triangle_sheet_coordinate_volume (s : Set (Fin 2 → ℝ)) (hs : MeasurableSet s) :
    volume (WithLp.toLp 2 '' s : Set (EuclideanSpace ℝ (Fin 2))) = volume s := by
  have hm : MeasurePreserving
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) volume volume := by
    exact?
  have he : (WithLp.toLp 2 '' s : Set (EuclideanSpace ℝ (Fin 2))) =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      exact ⟨WithLp.ofLp z, hz, rfl⟩
  rw [he]
  exact hm.measure_preimage hs.nullMeasurableSet
```
