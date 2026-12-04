```lean
namespace HalvingAction

theorem crossing_budget {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (H : ℕ → Set A) (q W : A → ENNReal)
    (hH : ∀ j, MeasurableSet (H j)) (hq : Measurable q)
    (hit : ∀ᵐ a ∂μ, ∀ j : ℕ, a ∈ H j → q a * (↑(j+1) : ENNReal) ≤ W a) :
    (∑' j, ∫⁻ a in H j, q a ∂μ) ≤ ∫⁻ a, W a ∂μ := by
  classical
  calc
    _ = ∑' j, ∫⁻ a, (H j).indicator q a ∂μ := by
      simp_rw [lintegral_indicator (hH _) q]
    _ = ∫⁻ a, ∑' j, (H j).indicator q a ∂μ :=
      (lintegral_tsum (fun j => (hq.indicator (hH j)).aemeasurable)).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hit] with a ha
      apply ENNReal.tsum_le_of_sum_range_le
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        by_cases hn : a ∈ H n
        · calc
            _ ≤ ∑ _j ∈ Finset.range (n+1), q a := by
              apply Finset.sum_le_sum
              intro j _
              by_cases hj : a ∈ H j <;> simp [hj]
            _ = q a * (↑(n+1) : ENNReal) := by simp [mul_comm]
            _ ≤ W a := ha n hn
        · simpa [Finset.sum_range_succ, hn] using ih

theorem flow_action_budget {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (ν : Measure B) (X : A → ℝ → B) (k : B → ℝ → ENNReal)
    {E T : ℝ}
    (flow : ∀ t ∈ Ioc 0 T, MeasurePreserving (fun a => X a t) μ ν)
    (hk : ∀ t ∈ Ioc 0 T, Measurable (fun x => k x t))
    (hprod : AEMeasurable (fun z : A × ℝ => k (X z.1 z.2) z.2)
      (μ.prod (volume.restrict (Ioc 0 T))))
    (energy : ∀ t ∈ Ioc 0 T, (∫⁻ x, k x t ∂ν) ≤ ENNReal.ofReal E) :
    (∫⁻ a, ∫⁻ t in Ioc 0 T, k (X a t) t ∂volume ∂μ) ≤
      ENNReal.ofReal E * ENNReal.ofReal T := by
  rw [lintegral_lintegral_swap (f := fun a t => k (X a t) t) hprod]
  calc
    _ ≤ ∫⁻ _t in Ioc 0 T, ENNReal.ofReal E := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      rw [(flow t ht).lintegral_comp (hk t ht)]
      exact energy t ht
    _ = _ := by simp [Real.volume_Ioc]

theorem closed_hit_set {A : Type*} [TopologicalSpace A] {T : ℝ} (r : A → ℝ → ℝ)
    (hr : Continuous (fun z : A × (Icc 0 T) => r z.1 z.2))
    (hbase : Continuous (fun a => r a 0)) (c : ℝ) :
    IsClosed {a | ∃ t ∈ Icc 0 T, c * r a t ≤ r a 0} := by
  letI : CompactSpace (Icc 0 T) := isCompact_Icc.compactSpace
  have hp : IsClosedMap (Prod.fst : A × (Icc 0 T) → A) := by exact?
  have hc : IsClosed {z : A × (Icc 0 T) | c * r z.1 z.2 ≤ r z.1 0} :=
    isClosed_le (continuous_const.mul hr) (hbase.comp continuous_fst)
  have he : {a | ∃ t ∈ Icc 0 T, c * r a t ≤ r a 0} =
      Prod.fst '' {z : A × (Icc 0 T) | c * r z.1 z.2 ≤ r z.1 0} := by
    ext a
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(a, ⟨t, ht⟩), h, rfl⟩
    · rintro ⟨⟨b,t⟩, h, rfl⟩
      exact ⟨t, t.property, h⟩
  rw [he]
  exact hp _ hc

end HalvingAction
```
