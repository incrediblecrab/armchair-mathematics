```lean
open scoped ENNReal

private theorem shiftedMesh_window_bound
    (S : Finset (ℤ × ℤ)) (a : ℝ × ℝ) (B : Set (ℝ × ℝ))
    (hB : MeasurableSet B) :
    (∑ k ∈ S, (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))
      ((fun z : ℝ × ℝ => a + ((k.1 : ℝ), (k.2 : ℝ)) + z) ⁻¹' B)) ≤
      volume B := by
  classical
  let Q := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  let d (k : ℤ × ℤ) := a + ((k.1 : ℝ), (k.2 : ℝ))
  let D (k : ℤ × ℤ) := B ∩ (fun z : ℝ × ℝ => z - d k) ⁻¹' Q
  have hQ : MeasurableSet Q := measurableSet_Ico.prod measurableSet_Ico
  have hD (k) : MeasurableSet (D k) :=
    hB.inter (hQ.preimage (measurable_id.sub measurable_const))
  have htile (k) :
      (volume.restrict Q) ((fun z : ℝ × ℝ => d k + z) ⁻¹' B) = volume (D k) := by
    have hp : MeasurePreserving (fun z : ℝ × ℝ => d k + z) volume volume := by
      first | exact measurePreserving_add_left volume (d k) | exact?
    calc
      _ = volume ((fun z : ℝ × ℝ => d k + z) ⁻¹' D k) := by
        rw [Measure.restrict_apply (hB.preimage hp.measurable)]
        congr 1
        ext z
        change (d k + z ∈ B ∧ z ∈ Q) ↔
          (d k + z ∈ B ∧ d k + z - d k ∈ Q)
        rw [show d k + z - d k = z by abel]
      _ = volume (D k) := by
        rw [← Measure.map_apply hp.measurable (hD k), hp.map_eq]
  have coord {x b : ℝ} {i j : ℤ}
      (hi : x - (b + (i : ℝ)) ∈ Ico (0 : ℝ) 1)
      (hj : x - (b + (j : ℝ)) ∈ Ico (0 : ℝ) 1) : i = j := by
    have h₁ : (i : ℝ) < (j : ℝ) + 1 := by linarith [hi.1, hj.2]
    have h₂ : (j : ℝ) < (i : ℝ) + 1 := by linarith [hj.1, hi.2]
    have h₃ : i < j + 1 := by exact_mod_cast h₁
    have h₄ : j < i + 1 := by exact_mod_cast h₂
    omega
  have hd (i j : ℤ × ℤ) (hij : i ≠ j) : Disjoint (D i) (D j) := by
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hij (Prod.ext (coord hi.2.1 hj.2.1) (coord hi.2.2 hj.2.2))
  calc
    _ = ∑ k ∈ S, volume (D k) := Finset.sum_congr rfl fun k _ => htile k
    _ = volume (⋃ k ∈ S, D k) := by
      symm
      apply measure_biUnion_finset <;> first
      | exact fun i _ j _ hij => hd i j hij
      | exact fun k _ => hD k
    _ ≤ volume B :=
      measure_mono (iUnion_subset fun k => iUnion_subset fun _ => inter_subset_left)

/-- Transfer a one-fold line-cover lower bound on a randomly shifted finite mesh.
`line i j` labels the line of direction `i` through site `j`; sites on the
same line pay only once. The active sites and the lower bound may both depend
on the shift. Each direction may use a different pivot coordinate. -/
theorem shiftedMesh_oneFold_price
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {m : ℕ}
    (μ : Measure Ω) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (chart : Fin m → Ω → ℝ × (ℝ × ℝ))
    (hchart : ∀ i, MeasurePreserving (chart i) μ
      (ν.prod (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))))
    (drift : Fin m → ℝ → ℝ × ℝ) (hdrift : ∀ i, Measurable (drift i))
    (line : Fin m → J → ℤ × ℤ) (active : Ω → Set J)
    (B : Fin m → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (w : Fin m → ℝ≥0∞) (L : Ω → ℝ≥0∞)
    (hcut : ∀ ω (T : Fin m → Finset (ℤ × ℤ)),
      (∀ j ∈ active ω, ∃ i, line i j ∈ T i) →
      L ω ≤ ∑ i, ∑ _k ∈ T i, w i)
    (hcover : ∀ ω j, j ∈ active ω → ∃ i : Fin m,
      drift i (chart i ω).1 + (((line i j).1 : ℝ), ((line i j).2 : ℝ)) +
        (chart i ω).2 ∈ B i) :
    (∫⁻ ω, L ω ∂μ) ≤ ∑ i, w i * volume (B i) := by
  classical
  let ρ : Measure (ℝ × ℝ) := volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
  let tags (i : Fin m) := Finset.univ.image (line i)
  let d (i : Fin m) (k : ℤ × ℤ) (t : ℝ) := drift i t + ((k.1 : ℝ), (k.2 : ℝ))
  let hit (i : Fin m) (k : ℤ × ℤ) :=
    (fun p : ℝ × (ℝ × ℝ) => d i k p.1 + p.2) ⁻¹' B i
  have hm (i k) : MeasurableSet (hit i k) :=
    (hB i).preimage ((((hdrift i).comp measurable_fst).add measurable_const).add measurable_snd)
  let bill (i : Fin m) (p : ℝ × (ℝ × ℝ)) : ℝ≥0∞ :=
    ∑ k ∈ tags i, (hit i k).indicator (fun _ => w i) p
  have hb (i) : Measurable (bill i) := by
    first
    | exact Finset.measurable_sum _ fun k _ => measurable_const.indicator (hm i k)
    | unfold bill; fun_prop
  have hpoint (ω) : L ω ≤ ∑ i, bill i (chart i ω) := by
    let T (i : Fin m) := (tags i).filter (fun k => chart i ω ∈ hit i k)
    have hc : ∀ j ∈ active ω, ∃ i, line i j ∈ T i := by
      intro j hj
      obtain ⟨i, hi⟩ := hcover ω j hj
      exact ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem (line i) (Finset.mem_univ j), hi⟩⟩
    simpa only [T, Finset.sum_filter, bill, Set.indicator] using hcut ω T hc
  have hslice (i : Fin m) (t : ℝ) :
      (∫⁻ z, bill i (t, z) ∂ρ) ≤ w i * volume (B i) := by
    let E (k : ℤ × ℤ) := (fun z : ℝ × ℝ => d i k t + z) ⁻¹' B i
    have hE (k) : MeasurableSet (E k) :=
      (hB i).preimage (measurable_const.add measurable_id)
    have hN (k) : Measurable ((E k).indicator (fun _ => w i)) :=
      measurable_const.indicator (hE k)
    change (∫⁻ z, ∑ k ∈ tags i, (E k).indicator (fun _ => w i) z ∂ρ) ≤ _
    first
    | rw [lintegral_finset_sum _ (fun k _ => hN k)]
    | rw [lintegral_finsetSum _ (fun k _ => hN k)]
    calc
      _ = ∑ k ∈ tags i, w i * ρ (E k) := by
        apply Finset.sum_congr rfl
        intro k _
        simp [lintegral_indicator (hE k), mul_comm]
      _ = w i * ∑ k ∈ tags i, ρ (E k) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_left' (shiftedMesh_window_bound (tags i) (drift i t) (B i) (hB i)) _
  have haxis (i : Fin m) :
      (∫⁻ ω, bill i (chart i ω) ∂μ) ≤ w i * volume (B i) := by
    have hmap : Measure.map (chart i) μ = ν.prod ρ := (hchart i).map_eq
    calc
      _ = ∫⁻ p, bill i p ∂(ν.prod ρ) := by
        rw [← hmap, lintegral_map (hb i) (hchart i).measurable]
      _ = ∫⁻ t, ∫⁻ z, bill i (t, z) ∂ρ ∂ν := lintegral_prod _ (hb i).aemeasurable
      _ ≤ ∫⁻ _ : ℝ, w i * volume (B i) ∂ν := lintegral_mono (hslice i)
      _ = _ := by simp
  calc
    _ ≤ ∫⁻ ω, ∑ i, bill i (chart i ω) ∂μ := lintegral_mono hpoint
    _ = ∑ i, ∫⁻ ω, bill i (chart i ω) ∂μ := by
      first
      | exact lintegral_finset_sum _ fun i _ => (hb i).comp (hchart i).measurable
      | exact lintegral_finsetSum _ fun i _ => (hb i).comp (hchart i).measurable
    _ ≤ _ := Finset.sum_le_sum fun i _ => haxis i
```
