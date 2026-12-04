```lean
theorem axial_loss_clipped_shadow_budget
    {K : Set Space} (hK : IsCompact K) (hc : Convex ℝ K)
    {u : Space} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    {B : Set Space} (hB : MeasurableSet B) :
    ((Measure.euclideanHausdorffMeasure 2 : Measure Space).prod volume)
        ((fun z : Space => (projection u z, inner ℝ u z)) ''
          ((K \ (fun z : Space => z + t • u) ⁻¹' K) ∩
            (projection u ⁻¹' B))) ≤
      ENNReal.ofReal t * Measure.euclideanHausdorffMeasure 2
        (B ∩ projection u '' K) := by
  let A := B ∩ projection u '' K
  let f (z : Space) := (projection u z, inner ℝ u z)
  let G (p : Space × ℝ) := p.1 + p.2 • u
  let H (p : Space × ℝ) := p.1 + (p.2 + t) • u
  let E := (Prod.fst ⁻¹' A) ∩ ((G ⁻¹' K) \ (H ⁻¹' K))
  have hπ : Continuous (projection u) := by
    unfold projection
    fun_prop
  have hA : MeasurableSet A := hB.inter (hK.image hπ).measurableSet
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hH : Continuous H := by dsimp [H]; fun_prop
  have hE : MeasurableSet E :=
    (measurable_fst hA).inter
      ((hG.measurable hK.measurableSet).diff (hH.measurable hK.measurableSet))
  have hsub :
      f '' ((K \ (fun z : Space => z + t • u) ⁻¹' K) ∩
        (projection u ⁻¹' B)) ⊆ E := by
    rintro _ ⟨z, hz, rfl⟩
    have hg : G (f z) = z := sub_add_cancel _ _
    have hh : H (f z) = z + t • u := by
      change (z - (inner ℝ u z) • u) + (inner ℝ u z + t) • u = _
      rw [add_smul, ← add_assoc, sub_add_cancel]
    refine ⟨⟨hz.2, ⟨z, hz.1.1, rfl⟩⟩, ?_, ?_⟩
    · change G (f z) ∈ K
      rw [hg]
      exact hz.1.1
    · change H (f z) ∉ K
      rw [hh]
      exact hz.1.2
  have hfiber (b : Space) :
      volume (Prod.mk b ⁻¹' E) ≤
        A.indicator (fun _ : Space => ENNReal.ofReal t) b := by
    by_cases hb : b ∈ A
    · rw [Set.indicator_of_mem hb]
      let S : Set ℝ := {r | b + r • u ∈ K}
      have hb₀ : inner ℝ u b = 0 := by
        obtain ⟨z, _, he⟩ := hb.2
        rw [← he]
        simp [projection, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu]
      have hbd : BddAbove S := by
        have hi : Continuous (fun z : Space => inner ℝ u z) := by fun_prop
        obtain ⟨R, hR⟩ := (hK.image hi).bddAbove
        refine ⟨R, ?_⟩
        intro q hq
        have hm : inner ℝ u (b + q • u) ∈ (fun z : Space => inner ℝ u z) '' K :=
          ⟨b + q • u, hq, rfl⟩
        simpa [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hu, hb₀] using hR hm
      have hI : Prod.mk b ⁻¹' E ⊆ Icc (sSup S - t) (sSup S) := by
        intro r hr
        have hrK : b + r • u ∈ K := hr.2.1
        have hout : b + (r + t) • u ∉ K := hr.2.2
        have hrs : r ∈ S := hrK
        have hcap : sSup S ≤ r + t := by
          refine csSup_le ⟨r, hrs⟩ ?_
          intro q hq
          by_contra! hfar
          have hd : 0 < q - r := by linarith
          let a := t / (q - r)
          have ha : 0 ≤ a := div_nonneg ht hd.le
          have ha' : a ≤ 1 := (div_le_one hd).2 (by linarith)
          have he : a * (q - r) = t := div_mul_cancel₀ _ hd.ne'
          have hcoef : (1-a)*r + a*q = r+t := by linarith only [he]
          have hqK : b + q • u ∈ K := hq
          have hm := hc hrK hqK (sub_nonneg.mpr ha') ha
            (show (1-a)+a=1 by ring)
          have hv : (1-a) • (b + r • u) + a • (b + q • u) =
              b + (r+t) • u := by
            rw [← hcoef]
            module
          exact hout (hv ▸ hm)
        exact ⟨by linarith only [hcap], le_csSup hbd hrs⟩
      calc
        volume (Prod.mk b ⁻¹' E) ≤ volume (Icc (sSup S - t) (sSup S)) :=
          measure_mono hI
        _ = ENNReal.ofReal t := by rw [Real.volume_Icc]; congr 1 <;> ring
    · have he : Prod.mk b ⁻¹' E = ∅ := by
        apply Set.Subset.antisymm _ (Set.empty_subset _)
        intro r hr
        exact (hb hr.1).elim
      simp [he, hb]
  calc
    _ ≤ ((Measure.euclideanHausdorffMeasure 2 : Measure Space).prod volume) E :=
      measure_mono hsub
    _ = ∫⁻ b, volume (Prod.mk b ⁻¹' E) ∂(Measure.euclideanHausdorffMeasure 2) :=
      Measure.prod_apply hE
    _ ≤ ∫⁻ b, A.indicator (fun _ : Space => ENNReal.ofReal t) b
          ∂(Measure.euclideanHausdorffMeasure 2) := lintegral_mono hfiber
    _ = _ := by rw [lintegral_indicator hA]; simp [A, mul_comm]
```
