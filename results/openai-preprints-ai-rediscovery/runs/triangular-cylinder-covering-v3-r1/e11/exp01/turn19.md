```lean
abbrev SweepPlane := EuclideanSpace ℝ (Fin 2)

theorem sweep_plane_submeasure (plane : SweepPlane → Space) (hp : Isometry plane) :
    Measure.map plane volume ≤ Measure.euclideanHausdorffMeasure 2 := by
  have H : Measure.euclideanHausdorffMeasure (Module.finrank ℝ SweepPlane) =
      (volume : Measure SweepPlane) := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have Hv : (Measure.euclideanHausdorffMeasure 2 : Measure SweepPlane) = volume := by
    simpa [SweepPlane] using H
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [Measure.map_apply hp.continuous.measurable hs,← Hv,
    ← hp.euclideanHausdorffMeasure_image (plane ⁻¹' s)]
  exact measure_mono (image_preimage_subset plane s)

theorem sweep_projection_fubini (u : Space)
    (chart : SweepPlane × ℝ ≃ᵐ Space)
    (hc : MeasurePreserving chart (volume.prod volume) volume)
    (plane : SweepPlane → Space) (hp : Isometry plane)
    (hproj : ∀ p t, projection u (chart (p,t)) = plane p)
    (ρ : Space → ℝ≥0∞) (hρ : Measurable ρ)
    (hline : ∀ p, (∫⁻ t : ℝ, ρ (chart (p,t))) ≤ 1) :
    Measure.map (projection u) (volume.withDensity ρ) ≤
      Measure.euclideanHausdorffMeasure 2 := by
  apply le_trans _ (sweep_plane_submeasure plane hp)
  have hm : Measurable (projection u) := by unfold projection; fun_prop
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [Measure.map_apply hm hs, Measure.map_apply hp.continuous.measurable hs,
    withDensity_apply _ (hm hs)]
  let f := (projection u ⁻¹' s).indicator ρ
  have hf : Measurable f := hρ.indicator (hm hs)
  rw [← lintegral_indicator (hm hs)]
  change (∫⁻ z, f z) ≤ _
  rw [← hc.lintegral_comp_emb chart.measurableEmbedding f]
  rw [lintegral_prod (fun a : SweepPlane × ℝ => f (chart a))
    (μ := volume) (ν := volume) (hf.comp chart.measurable).aemeasurable]
  calc
    _ ≤ ∫⁻ p, (plane ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) p := by
      apply lintegral_mono
      intro p
      by_cases h : plane p ∈ s
      · rw [indicator_of_mem (show p ∈ plane ⁻¹' s from h)]
        refine le_trans ?_ (hline p)
        apply lintegral_mono
        intro t
        have hmem : chart (p,t) ∈ projection u ⁻¹' s := by
          change projection u (chart (p,t)) ∈ s
          rwa [hproj]
        exact le_of_eq (indicator_of_mem hmem ρ)
      · rw [indicator_of_notMem (show p ∉ plane ⁻¹' s from h)]
        have hz (t : ℝ) : f (chart (p,t)) = 0 := by
          apply indicator_of_notMem
          change projection u (chart (p,t)) ∉ s
          rwa [hproj]
        calc
          _ = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) := lintegral_congr hz
          _ ≤ _ := by simp
    _ = _ := by simp [lintegral_indicator (hp.continuous.measurable hs)]

theorem sweep_cover_priced {K : Set Space} {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (ρ : Space → ℝ≥0∞) (hρ : Measurable ρ)
    (J : ℝ) (hJ : ENNReal.ofReal (J/4) ≤ volume.withDensity ρ K)
    (charts : ∀ i, ∃ (e : SweepPlane × ℝ ≃ᵐ Space) (p : SweepPlane → Space),
      MeasurePreserving e (volume.prod volume) volume ∧ Isometry p ∧
      (∀ y t, projection (c i).axis (e (y,t)) = p y) ∧
      (∀ y, (∫⁻ t : ℝ, ρ (e (y,t))) ≤ 1)) :
    J/4 ≤ totalArea c := by
  have H := hJ.trans (cover_bound_of_dominated_projections hc (volume.withDensity ρ)
    (by
      intro i
      obtain ⟨e,p,he,hp,hpr,hl⟩ := charts i
      exact sweep_projection_fubini _ e he p hp hpr ρ hρ hl))
  have hpos : 0 ≤ totalArea c := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_le_ofReal_iff hpos).mp H

private theorem sweep_rank_one_step {ι : Type*} [Fintype ι]
    (s f : ι → ℝ) (hs : ∀ i, s i ≤ 1) (ht : ∀ i, s i = 1 → f i = 0)
    (hf : ∃ i, f i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, s i + t * (f i)^2 ≤ 1) ∧
      (∀ i, s i = 1 → s i + t * (f i)^2 = 1) ∧
      ∃ i, f i ≠ 0 ∧ s i + t * (f i)^2 = 1 := by
  classical
  let S := Finset.univ.filter (fun i => f i ≠ 0)
  let price := fun i => (1 - s i) / (f i)^2
  obtain ⟨i, hi⟩ := hf
  have hn : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S price hn
  have hj' : f j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hp (k) (hk : f k ≠ 0) : 0 < (f k)^2 := sq_pos_of_ne_zero hk
  have hsj : s j < 1 := lt_of_le_of_ne (hs j) (fun h => hj' (ht j h))
  refine ⟨price j, div_pos (sub_pos.mpr hsj) (hp j hj'), ?_, ?_, j, hj', ?_⟩
  · intro k
    by_cases hk : f k = 0
    · simpa [hk] using hs k
    · have h := (le_div_iff₀ (hp k hk)).mp
          (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
      linarith only [h]
  · intro k hk
    simp [ht k hk, hk]
  · dsimp [price]
    rw [div_mul_cancel₀ _ (hp j hj').ne']
    ring

def sweepEdgeSquare {ι : Type*} (s : ι → ι → ℝ) :
    List (ℝ × (ι → ℝ)) → ι → ι → ℝ
  | [], i, j => s i j
  | (t,f)::l, i, j => sweepEdgeSquare s l i j + t*(f i-f j)^2

theorem sweep_tight_graph_completion {ι : Type*} [Fintype ι]
    (s : ι → ι → ℝ) (hs : ∀ i j, s i j ≤ 1) :
    ∃ l : List (ℝ × (ι → ℝ)), (∀ w ∈ l, 0 < w.1) ∧
      (∀ i j, sweepEdgeSquare s l i j ≤ 1) ∧
      (∀ i j, s i j = 1 → sweepEdgeSquare s l i j = 1) ∧
      ∀ a : ι → ℝ, (∀ i j, sweepEdgeSquare s l i j = 1 → a i = a j) →
        ∀ i j, a i = a j := by
  classical
  let good (l : List (ℝ × (ι → ℝ))) : Prop :=
    (∀ w ∈ l, 0 < w.1) ∧ (∀ i j, sweepEdgeSquare s l i j ≤ 1) ∧
      (∀ i j, s i j = 1 → sweepEdgeSquare s l i j = 1)
  let tight (l : List (ℝ × (ι → ℝ))) :=
    (Finset.univ : Finset (ι × ι)).filter (fun p => sweepEdgeSquare s l p.1 p.2 = 1)
  let N := (Finset.range (Fintype.card (ι × ι) + 1)).filter
    (fun n => ∃ l, good l ∧ (tight l).card = n)
  have entry (l) (hl : good l) : (tight l).card ∈ N :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_univ _)),l,hl,rfl⟩
  have initial : good [] := ⟨by simp,hs,fun _ _ h => h⟩
  have hN : N.Nonempty := ⟨_,entry [] initial⟩
  obtain ⟨l,hl,hcard⟩ := (Finset.mem_filter.mp (Finset.max'_mem N hN)).2
  refine ⟨l,hl.1,hl.2.1,hl.2.2,?_⟩
  intro a ha i j
  by_contra hn
  let f (z : ι × ι) := a z.1 - a z.2
  obtain ⟨t,ht,hcap,hkeep,k,hk,hnew⟩ :=
    sweep_rank_one_step (fun z : ι × ι => sweepEdgeSquare s l z.1 z.2) f
      (fun z => hl.2.1 _ _) (fun z hz => sub_eq_zero.mpr (ha _ _ hz))
      ⟨(i,j),sub_ne_zero.mpr hn⟩
  let l' := (t,a)::l
  have H : good l' := by
    refine ⟨?_,fun i j => hcap (i,j),fun i j h => hkeep (i,j) (hl.2.2 _ _ h)⟩
    intro w hw
    rcases List.mem_cons.mp hw with he|hw
    · simpa only [he] using ht
    · exact hl.1 w hw
  have hsub : tight l ⊆ tight l' := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkeep z (Finset.mem_filter.mp hz).2⟩
  have outside : k ∉ tight l := fun h =>
    hk (sub_eq_zero.mpr (ha _ _ (Finset.mem_filter.mp h).2))
  have inside : k ∈ tight l' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnew⟩
  have hstrict : tight l < tight l' := lt_of_le_of_ne hsub
    (fun he => outside (he.symm ▸ inside))
  have hlt := Finset.card_lt_card hstrict
  have hle := Finset.le_max' N _ (entry l' H)
  omega

theorem sweep_tight_crosses_cuts {ι : Type*} (R : ι → ι → Prop)
    (hconn : ∀ a : ι → ℝ, (∀ i j, R i j → a i = a j) → ∀ i j, a i = a j)
    (S : Set ι) (hs : S.Nonempty) (ht : Sᶜ.Nonempty) :
    ∃ i ∈ S, ∃ j ∉ S, R i j ∨ R j i := by
  classical
  by_contra hn
  let a := fun i : ι => if i ∈ S then (1:ℝ) else 0
  have hedge (i j) (hR : R i j) : a i = a j := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [a,hi,hj]
    · exact False.elim (hn ⟨i,hi,j,hj,Or.inl hR⟩)
    · exact False.elim (hn ⟨j,hj,i,hi,Or.inr hR⟩)
    · simp [a,hi,hj]
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  have hj' : j ∉ S := hj
  simpa [a,hi,hj'] using hconn a hedge i j
```
