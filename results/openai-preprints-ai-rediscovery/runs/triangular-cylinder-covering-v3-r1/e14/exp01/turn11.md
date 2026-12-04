```lean
open scoped ENNReal Classical

private theorem motif_projection_add (u x y : Space) :
    projection u (x + y) = projection u x + projection u y := by
  unfold projection
  rw [inner_add_right, add_smul]
  abel

theorem motif_fiber_count {m : ℕ} (c : Fin m → Cylinder) (F : Finset Space)
    (k : ℕ) (hk : ∀ i p, (F.filter fun v => projection (c i).axis v = p).card ≤ k)
    (L : Fin m → Finset Space)
    (hL : ∀ v ∈ F, ∃ i, projection (c i).axis v ∈ L i) :
    F.card ≤ k * ∑ i, (L i).card := by
  classical
  let G (i : Fin m) (p : Space) := F.filter fun v => projection (c i).axis v = p
  let H (i : Fin m) := (L i).biUnion (G i)
  have hsub : F ⊆ Finset.univ.biUnion H := by
    intro v hv
    obtain ⟨i, hi⟩ := hL v hv
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨_, hi, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩⟩
  have hcard (i : Fin m) : (H i).card ≤ k * (L i).card := by
    calc
      _ ≤ ∑ p ∈ L i, (G i p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ L i, k := Finset.sum_le_sum fun p _ => hk i p
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ (Finset.univ.biUnion H).card := Finset.card_le_card hsub
    _ ≤ ∑ i, (H i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, k * (L i).card := Finset.sum_le_sum fun i _ => hcard i
    _ = _ := (Finset.mul_sum ..).symm

theorem motif_translation_charge {K : Set Space} {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (F : Finset Space) (tags : Fin m → Finset Space) (r : ℕ)
    (htags : ∀ i, ∀ v ∈ F, projection (c i).axis v ∈ tags i)
    (hr : ∀ L : Fin m → Finset Space,
      (∀ v ∈ F, ∃ i, projection (c i).axis v ∈ L i) → r ≤ ∑ i, (L i).card)
    (z : Space) (hz : ∀ v ∈ F, z + v ∈ K) :
    r ≤ ∑ i, ((tags i).filter fun p => projection (c i).axis z + p ∈ (c i).base).card := by
  apply hr
  intro v hv
  obtain ⟨i, hi⟩ := hc _ (hz v hv)
  rw [quarterGrid_carrier_eq_preimage] at hi
  change projection (c i).axis (z + v) ∈ (c i).base at hi
  rw [motif_projection_add] at hi
  exact ⟨i, Finset.mem_filter.mpr ⟨htags i v hv, hi⟩⟩

private theorem motif_lintegral_sum {ι : Type*} (ν : Measure Space) (s : Finset ι)
    (f : ι → Space → ℝ≥0∞) (hf : ∀ a, Measurable (f a)) :
    (∫⁻ z, ∑ a ∈ s, f a z ∂ν) = ∑ a ∈ s, ∫⁻ z, f a z ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a), ih]

theorem motif_mixture_cover_bound {K : Set Space} {m n : ℕ}
    (c : Fin m → Cylinder) (hc : Covers K c)
    (F : Fin n → Finset Space) (tags : Fin n → Fin m → Finset Space)
    (r : Fin n → ℕ) (μ : Fin n → Measure Space)
    (htags : ∀ t i, ∀ v ∈ F t, projection (c i).axis v ∈ tags t i)
    (hr : ∀ t, ∀ L : Fin m → Finset Space,
      (∀ v ∈ F t, ∃ i, projection (c i).axis v ∈ L i) → r t ≤ ∑ i, (L i).card)
    (hin : ∀ t, ∀ᵐ z ∂μ t, ∀ v ∈ F t, z + v ∈ K)
    (hdom : ∀ i, ∀ B : Set Space, MeasurableSet B →
      (∑ t, ∑ p ∈ tags t i, μ t ((fun z => projection (c i).axis z + p) ⁻¹' B)) ≤
        Measure.euclideanHausdorffMeasure 2 B) :
    (∑ t, (r t : ℝ≥0∞) * μ t Set.univ) ≤ ENNReal.ofReal (totalArea c) := by
  classical
  let pre (i : Fin m) (p : Space) : Set Space :=
    (fun z => projection (c i).axis z + p) ⁻¹' (c i).base
  let g (i : Fin m) (p : Space) : Space → ℝ≥0∞ :=
    (pre i p).indicator fun _ => 1
  have hp (i : Fin m) (p : Space) : MeasurableSet (pre i p) := by
    have hm : Measurable (fun z => projection (c i).axis z + p) := by
      unfold projection
      fun_prop
    exact hm (c i).measurable
  have hg (i : Fin m) (p : Space) : Measurable (g i p) :=
    measurable_const.indicator (hp i p)
  have hgs (i : Fin m) (s : Finset Space) : Measurable (fun z => ∑ p ∈ s, g i p z) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      first
      | simpa only [Pi.add_def] using (hg i a).add ih
      | exact measurable_add.comp ((hg i a).prodMk ih)
      | fun_prop (disch := solve_by_elim)
  have he (t : Fin n) (i : Fin m) (z : Space) :
      (((tags t i).filter fun p => projection (c i).axis z + p ∈ (c i).base).card : ℝ≥0∞) =
        ∑ p ∈ tags t i, g i p z := by
    calc
      _ = ∑ _p ∈ (tags t i).filter (fun p => projection (c i).axis z + p ∈ (c i).base),
            (1 : ℝ≥0∞) := by simp
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : projection (c i).axis z + p ∈ (c i).base <;> simp [g, pre, h]
  have hmass (t : Fin n) :
      (r t : ℝ≥0∞) * μ t Set.univ ≤ ∑ i, ∑ p ∈ tags t i, μ t (pre i p) := by
    calc
      _ = ∫⁻ _z : Space, (r t : ℝ≥0∞) ∂μ t := by simp
      _ ≤ ∫⁻ z, ∑ i, ∑ p ∈ tags t i, g i p z ∂μ t := by
        apply lintegral_mono_ae
        filter_upwards [hin t] with z hz
        simp_rw [← he]
        exact_mod_cast motif_translation_charge c hc (F t) (tags t) (r t) (htags t) (hr t) z hz
      _ = _ := by
        rw [motif_lintegral_sum (μ t) Finset.univ
          (fun i z => ∑ p ∈ tags t i, g i p z) (fun i => hgs i (tags t i))]
        apply Finset.sum_congr rfl
        intro i _
        rw [motif_lintegral_sum (μ t) (tags t i) (g i) (hg i)]
        apply Finset.sum_congr rfl
        intro p _
        simp [g, lintegral_indicator, hp]
  calc
    _ ≤ ∑ t, ∑ i, ∑ p ∈ tags t i, μ t (pre i p) :=
      Finset.sum_le_sum fun t _ => hmass t
    _ = ∑ i, ∑ t, ∑ p ∈ tags t i, μ t (pre i p) := Finset.sum_comm
    _ ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base :=
      Finset.sum_le_sum fun i _ => hdom i _ (c i).measurable
    _ = _ := by
      unfold totalArea
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_congr rfl fun i _ =>
          (ENNReal.ofReal_toReal (c i).finite_area).symm
      · exact fun i _ => ENNReal.toReal_nonneg
```
