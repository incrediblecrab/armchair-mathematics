```lean
open scoped ENNReal

namespace BipyramidOverlap

-- A single oblique footprint pays s times its area. All residual volume
-- beyond that charge lies in the overlap with a height-s translate.
theorem footprint_mass_le_shift {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K R : Set (X × ℝ)) (W : Set X)
    (hK : MeasurableSet K) (hR : MeasurableSet R) (hW : MeasurableSet W)
    (hRK : R ⊆ K) (hRW : ∀ z ∈ R, z.1 ∈ W)
    (hsec : ∀ x : X, ∃ l u : ℝ, Prod.mk x ⁻¹' K = Icc l u)
    (s : ℝ) (hs : 0 ≤ s) :
    (μ.prod volume) R ≤ ENNReal.ofReal s * μ W +
      (μ.prod volume) (K ∩ (fun z : X × ℝ => (z.1, z.2+s)) ⁻¹' K) := by
  classical
  let D := K ∩ (fun z : X × ℝ => (z.1, z.2+s)) ⁻¹' K
  have hD : MeasurableSet D := hK.inter (hK.preimage (by fun_prop))
  let charge := W.indicator (fun _ => ENNReal.ofReal s)
  have hc : Measurable charge := measurable_const.indicator hW
  have bound (x : X) :
      volume (Prod.mk x ⁻¹' R) ≤ charge x + volume (Prod.mk x ⁻¹' D) := by
    by_cases hx : x ∈ W
    · obtain ⟨l,u,he⟩ := hsec x
      have key (t : ℝ) : (x,t) ∈ K ↔ t ∈ Icc l u := Set.ext_iff.mp he t
      have hsub : Prod.mk x ⁻¹' R ⊆ Ioc (u-s) u ∪ Prod.mk x ⁻¹' D := by
        intro t ht
        have hkt : (x,t) ∈ K := hRK ht
        obtain ⟨hl,hu⟩ := (key t).mp hkt
        by_cases hup : t+s ≤ u
        · exact Or.inr ⟨hkt, (key (t+s)).mpr ⟨by linarith,hup⟩⟩
        · exact Or.inl ⟨by linarith,hu⟩
      calc
        _ ≤ volume (Ioc (u-s) u ∪ Prod.mk x ⁻¹' D) := measure_mono hsub
        _ ≤ volume (Ioc (u-s) u) + volume (Prod.mk x ⁻¹' D) := measure_union_le _ _
        _ = _ := by simp [charge, hx, Real.volume_Ioc, show u-(u-s)=s by ring]
    · have he : Prod.mk x ⁻¹' R = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun t ht => hx (hRW (x,t) ht)
      simp [he]
  change (μ.prod volume) R ≤ ENNReal.ofReal s * μ W + (μ.prod volume) D
  rw [Measure.prod_apply hR, Measure.prod_apply hD]
  calc
    _ ≤ ∫⁻ x, charge x + volume (Prod.mk x ⁻¹' D) ∂μ := lintegral_mono bound
    _ = _ := by
      rw [lintegral_add_left hc]
      simp [charge, lintegral_indicator hW]

end BipyramidOverlap
```
