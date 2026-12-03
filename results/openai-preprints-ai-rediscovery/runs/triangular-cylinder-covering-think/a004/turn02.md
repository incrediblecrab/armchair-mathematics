```lean
open scoped ENNReal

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
  have hQ : volume Q = 1 := by
    simp [Q, Real.volume_Icc_pi]
  have hreflect : volume ((fun x : Fin 2 → ℝ => 1 - x) ⁻¹' T) = volume T := by
    first
    | exact (measurePreserving_sub_left volume (1 : Fin 2 → ℝ)).measure_preimage
        hT.nullMeasurableSet
    | exact (measurePreserving_sub_left volume (1 : Fin 2 → ℝ)).measure_preimage hT
    | simp
  have hhalf : (1 : ℝ≥0∞) ≤ volume T + volume T := by
    have hsub : Q ⊆ T ∪ ((fun x : Fin 2 → ℝ => 1 - x) ⁻¹' T) := by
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
      _ ≤ volume (T ∪ ((fun x : Fin 2 → ℝ => 1 - x) ⁻¹' T)) := measure_mono hsub
      _ ≤ volume T + volume ((fun x : Fin 2 → ℝ => 1 - x) ⁻¹' T) :=
        measure_union_le _ _
      _ = _ := by rw [hreflect]
  let A (i : Fin m) := (fun x => w i + F i x) ⁻¹' B i
  have hpiece (i : Fin m) : ENNReal.ofReal d * volume (A i) ≤ volume (B i) := by
    calc
      _ ≤ ENNReal.ofReal |LinearMap.det (F i)| * volume (A i) := by
        gcongr <;> exact hd i
      _ = volume (F i '' A i) := by
        symm
        first
        | exact Measure.addHaar_image_linearMap volume (F i) (A i)
        | exact?
      _ ≤ volume ((fun y => w i + y) ⁻¹' B i) := by
        apply measure_mono
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      _ = volume (B i) := by
        first
        | exact (measurePreserving_add_left volume (w i)).measure_preimage
            (hB i).nullMeasurableSet
        | exact (measurePreserving_add_left volume (w i)).measure_preimage (hB i)
        | simp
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

#find Measure.euclideanHausdorffMeasure _ (_ '' _ : Set Space) = _
#find (Measure.euclideanHausdorffMeasure _ : Measure (EuclideanSpace ℝ (Fin 2))) = volume
```
