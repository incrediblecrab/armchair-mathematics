```lean
theorem moving_probe_line_cut_price_of_aggregate
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : Set Space} {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c)
    (Q : Ω → Set Space) (hQ : ∀ᵐ t ∂μ, Q t ⊆ K)
    (n : Fin m → ℕ) (site : (i : Fin m) → Fin (n i) → Ω → Space)
    (hs : ∀ i j, Measurable (site i j))
    (hgrid : ∀ᵐ t ∂μ, ∀ z ∈ Q t, ∀ i, ∃ j,
      projection (c i).axis z = site i j t)
    (w : Fin m → ℝ≥0∞)
    (hbudget : ∀ i, (∑ j, w i * μ (site i j ⁻¹' (c i).base)) ≤
      Measure.euclideanHausdorffMeasure 2 (c i).base)
    (L : Ω → ℝ≥0∞)
    (hcut : ∀ᵐ t ∂μ, ∀ F : (i : Fin m) → Finset (Fin (n i)),
      (∀ z ∈ Q t, ∃ i j, j ∈ F i ∧ projection (c i).axis z = site i j t) →
      L t ≤ ∑ i, (F i).card • w i) :
    (∫⁻ t, L t ∂μ) ≤ ENNReal.ofReal (totalArea c) := by
  classical
  let A (i : Fin m) (j : Fin (n i)) := site i j ⁻¹' (c i).base
  let hit (i : Fin m) (j : Fin (n i)) :=
    (A i j).indicator (fun _ : Ω => w i)
  have hA (i : Fin m) (j : Fin (n i)) : MeasurableSet (A i j) :=
    (c i).measurable.preimage (hs i j)
  have hm (i : Fin m) (j : Fin (n i)) : Measurable (hit i j) :=
    measurable_const.indicator (hA i j)
  have hpoint : ∀ᵐ t ∂μ, L t ≤ ∑ i, ∑ j, hit i j t := by
    filter_upwards [hQ, hgrid, hcut] with t hsub hlines hprice
    let F (i : Fin m) := Finset.univ.filter (fun j : Fin (n i) => t ∈ A i j)
    have hcover : ∀ z ∈ Q t, ∃ i j, j ∈ F i ∧
        projection (c i).axis z = site i j t := by
      intro z hz
      obtain ⟨i, hi⟩ := hc z (hsub hz)
      obtain ⟨j, hj⟩ := hlines z hz i
      rw [quarterGrid_carrier_eq_preimage] at hi
      refine ⟨i, j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
      change site i j t ∈ (c i).base
      rw [← hj]
      exact hi
    apply (hprice F hcover).trans_eq
    apply Finset.sum_congr rfl
    intro i _
    calc
      (F i).card • w i = ∑ _j ∈ F i, w i := by simp
      _ = ∑ j, hit i j t := by simp only [F, Finset.sum_filter, hit, Set.indicator]
  have hrow (i : Fin m) :
      (∑ j, ∫⁻ t, hit i j t ∂μ) ≤ Measure.euclideanHausdorffMeasure 2 (c i).base := by
    calc
      _ = ∑ j, w i * μ (site i j ⁻¹' (c i).base) := by
        apply Finset.sum_congr rfl
        intro j _
        change (∫⁻ t, (A i j).indicator (fun _ : Ω => w i) t ∂μ) = w i * μ (A i j)
        rw [lintegral_indicator (hA i j)]
        simp
      _ ≤ _ := hbudget i
  have hlin {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
      (hf : ∀ i, Measurable (f i)) :
      (∫⁻ t, ∑ i ∈ s, f i t ∂μ) = ∑ i ∈ s, ∫⁻ t, f i t ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [lintegral_add_left (hf i), ih]
  have hsum (i : Fin m) : Measurable (fun t => ∑ j, hit i j t) := by fun_prop
  calc
    _ ≤ ∫⁻ t, ∑ i, ∑ j, hit i j t ∂μ := lintegral_mono_ae hpoint
    _ = ∑ i, ∫⁻ t, ∑ j, hit i j t ∂μ :=
      hlin Finset.univ (fun i t => ∑ j, hit i j t) hsum
    _ = ∑ i, ∑ j, ∫⁻ t, hit i j t ∂μ :=
      Finset.sum_congr rfl fun i _ => hlin Finset.univ (hit i) (hm i)
    _ ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = ENNReal.ofReal (totalArea c) := by
      unfold totalArea
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_congr rfl fun i _ =>
          (ENNReal.ofReal_toReal (c i).finite_area).symm
      · exact fun i _ => ENNReal.toReal_nonneg

theorem moving_probe_line_cut_price
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : Set Space} {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c)
    (Q : Ω → Set Space) (hQ : ∀ᵐ t ∂μ, Q t ⊆ K)
    (n : Fin m → ℕ) (site : (i : Fin m) → Fin (n i) → Ω → Space)
    (hs : ∀ i j, Measurable (site i j))
    (hgrid : ∀ᵐ t ∂μ, ∀ z ∈ Q t, ∀ i, ∃ j,
      projection (c i).axis z = site i j t)
    (tile : (i : Fin m) → Fin (n i) → Set Space)
    (ht : ∀ i j, MeasurableSet (tile i j))
    (hd : ∀ i j k, j ≠ k → Disjoint (tile i j) (tile i k))
    (w : Fin m → ℝ≥0∞)
    (hbudget : ∀ i j, w i • Measure.map (site i j) μ ≤
      (Measure.euclideanHausdorffMeasure 2).restrict (tile i j))
    (L : Ω → ℝ≥0∞)
    (hcut : ∀ᵐ t ∂μ, ∀ F : (i : Fin m) → Finset (Fin (n i)),
      (∀ z ∈ Q t, ∃ i j, j ∈ F i ∧ projection (c i).axis z = site i j t) →
      L t ≤ ∑ i, (F i).card • w i) :
    (∫⁻ t, L t ∂μ) ≤ ENNReal.ofReal (totalArea c) := by
  classical
  refine moving_probe_line_cut_price_of_aggregate μ c hc Q hQ n site hs hgrid w ?_ L hcut
  intro i
  have hdis : Pairwise (fun j k : Fin (n i) =>
      Disjoint ((c i).base ∩ tile i j) ((c i).base ∩ tile i k)) :=
    fun j k hjk => (hd i j k hjk).mono inter_subset_right inter_subset_right
  calc
    _ ≤ ∑ j, Measure.euclideanHausdorffMeasure 2 ((c i).base ∩ tile i j) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (hs i j) (c i).measurable,
        Measure.restrict_apply (c i).measurable] using hbudget i j (c i).base
    _ = Measure.euclideanHausdorffMeasure 2 (⋃ j, (c i).base ∩ tile i j) := by
      rw [measure_iUnion hdis (fun j => (c i).measurable.inter (ht i j)), tsum_fintype]
    _ ≤ _ := measure_mono (iUnion_subset fun _ => inter_subset_left)
```
