```lean
open scoped ENNReal in
theorem strictDeficit_round_to_whole_cells
    {K : Set Space} (hK : IsConvexBody K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (hgap : totalArea c < minShadowArea K / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (Q : Fin n → Set Space),
      (∀ j, IsCompact (Q j)) →
      (∀ j, (Q j).Nonempty) →
      (∀ j, Q j ⊆ K) →
      (∀ j, ∀ x ∈ Q j, ∀ y ∈ Q j, dist x y < δ) →
      K ⊆ ⋃ j, Q j →
      ∃ (tag : Fin n → Fin m) (d : Fin m → Cylinder),
        (∀ i, (d i).axis = (c i).axis ∧
          (d i).base = ⋃ j : {k : Fin n // tag k = i},
            projection (c i).axis '' (Q j.1)) ∧
        Covers K d ∧ totalArea d < minShadowArea K / 2 := by
  classical
  let μ : Measure Space := Measure.euclideanHausdorffMeasure 2
  let S (i : Fin m) := projection (c i).axis '' K
  have hnonneg : 0 ≤ totalArea c :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hfin (i : Fin m) : μ (S i) ≠ ⊤ := by
    let T : Set ℝ := {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}
    have hb : BddBelow T := by
      refine ⟨0, ?_⟩
      rintro a ⟨u, _, rfl⟩
      exact ENNReal.toReal_nonneg
    have ha : shadowArea K (c i).axis ∈ T :=
      ⟨(c i).axis, (c i).unit_axis, rfl⟩
    have hlow : minShadowArea K ≤ (μ (S i)).toReal := csInf_le hb ha
    intro h
    rw [h, ENNReal.toReal_top] at hlow
    linarith
  let ε := (minShadowArea K / 2 - totalArea c) / ((m : ℝ) + 1)
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) hm
  have hbudget : totalArea c + (m : ℝ) * ε < minShadowArea K / 2 := by
    have he : ε * ((m : ℝ) + 1) = minShadowArea K / 2 - totalArea c :=
      div_mul_cancel₀ _ hm.ne'
    linarith only [he, hε]
  have hopen (i : Fin m) : ∃ O : Set Space, IsOpen O ∧ (c i).base ⊆ O ∧
      μ (O ∩ S i) ≤ ENNReal.ofReal (area (c i).base + ε) := by
    let ν : Measure Space := μ.restrict (S i)
    letI : IsFiniteMeasure ν := ⟨by
      simpa [ν] using (lt_top_iff_ne_top.mpr (hfin i))⟩
    have ha : 0 ≤ area (c i).base := ENNReal.toReal_nonneg
    have ht : ν (c i).base < ENNReal.ofReal (area (c i).base + ε) := by
      calc
        ν (c i).base = μ ((c i).base ∩ S i) := Measure.restrict_apply (c i).measurable
        _ ≤ μ (c i).base := measure_mono inter_subset_left
        _ = ENNReal.ofReal (area (c i).base) :=
          (ENNReal.ofReal_toReal (c i).finite_area).symm
        _ < _ := by
          by_contra! h
          have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
          rw [ENNReal.toReal_ofReal (add_nonneg ha hε.le), ENNReal.toReal_ofReal ha] at hh
          linarith
    obtain ⟨V, hBV, hV, hν⟩ : ∃ V : Set Space, (c i).base ⊆ V ∧ IsOpen V ∧
        ν V < ENNReal.ofReal (area (c i).base + ε) := by
      first
      | exact Set.exists_isOpen_lt_of_lt _ ht
      | exact Set.exists_isOpen_lt_of_lt _ _ ht
      | exact (c i).measurable.exists_isOpen_lt_of_lt ht
      | exact?
    refine ⟨V, hV, hBV, ?_⟩
    simpa only [ν, Measure.restrict_apply hV.measurableSet] using hν.le
  choose O hO hbase hprice using hopen
  let U (i : Fin m) := projection (c i).axis ⁻¹' (O i)
  have hproj (i : Fin m) : Continuous (projection (c i).axis) := by
    unfold projection
    fun_prop
  have hU (i : Fin m) : IsOpen (U i) := (hO i).preimage (hproj i)
  have hKU : K ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    rw [quarterGrid_carrier_eq_preimage] at hi
    exact Set.mem_iUnion.mpr ⟨i, hbase i hi⟩
  obtain ⟨δ, hδ, hmesh⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∃ i, Metric.ball x δ ⊆ U i := by
    first
    | exact lebesgue_number_lemma_of_metric hK.1 hU hKU
    | exact Metric.lebesgue_number_lemma_of_metric hK.1 hU hKU
    | exact?
  refine ⟨δ, hδ, ?_⟩
  intro n Q hcompact hne hsub hdiam hcov
  have hassign (j : Fin n) : ∃ i, Q j ⊆ U i := by
    obtain ⟨x, hx⟩ := hne j
    obtain ⟨i, hi⟩ := hmesh x (hsub j hx)
    exact ⟨i, fun y hy => hi (Metric.mem_ball.mpr (hdiam j y hy x hx))⟩
  choose tag htag using hassign
  let B (i : Fin m) := ⋃ j : {k : Fin n // tag k = i},
    projection (c i).axis '' (Q j.1)
  have hBc (i : Fin m) : IsCompact (B i) := by
    unfold B
    exact isCompact_iUnion fun j => (hcompact j.1).image (hproj i)
  have hBs (i : Fin m) : B i ⊆ O i ∩ S i := by
    intro z hz
    change z ∈ ⋃ j : {k : Fin n // tag k = i},
      projection (c i).axis '' (Q j.1) at hz
    obtain ⟨j, x, hx, rfl⟩ := Set.mem_iUnion.mp hz
    have hh := htag j.1 hx
    rw [j.property] at hh
    exact ⟨hh, ⟨x, hsub j.1 hx, rfl⟩⟩
  have hBp (i : Fin m) : μ (B i) ≤ ENNReal.ofReal (area (c i).base + ε) :=
    (measure_mono (hBs i)).trans (hprice i)
  let d : Fin m → Cylinder := fun i =>
    { axis := (c i).axis
      base := B i
      unit_axis := (c i).unit_axis
      perpendicular := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := (hBs i hz).2
        simp [projection, inner_sub_right, real_inner_smul_right, (c i).unit_axis]
      measurable := (hBc i).isClosed.measurableSet
      finite_area := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBp i) }
  refine ⟨tag, d, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hx)
    refine ⟨tag j, ?_⟩
    rw [quarterGrid_carrier_eq_preimage]
    change projection (c (tag j)).axis x ∈ B (tag j)
    exact Set.mem_iUnion.mpr ⟨⟨j, rfl⟩, ⟨x, hj, rfl⟩⟩
  · have hr (i : Fin m) : area (d i).base ≤ area (c i).base + ε := by
      change (μ (B i)).toReal ≤ _
      have ha : 0 ≤ area (c i).base := ENNReal.toReal_nonneg
      simpa only [ENNReal.toReal_ofReal (add_nonneg ha hε.le)] using
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBp i))
    calc
      totalArea d ≤ ∑ i, (area (c i).base + ε) := Finset.sum_le_sum fun i _ => hr i
      _ = totalArea c + (m : ℝ) * ε := by
        simp [totalArea, Finset.sum_add_distrib, nsmul_eq_mul]
      _ < minShadowArea K / 2 := hbudget
```
