```lean
open MeasureTheory Set
open scoped BigOperators Interval

namespace GaussianFlux

abbrev X := EuclideanSpace ℝ (Fin 3)

#check integrable_map_measure
#check integrableOn_const
#check MeasurePreserving.integrable_comp
#check integral_const_mul

set_option maxHeartbeats 800000 in
theorem integral_directional_zero {J S : X → ℝ} (w : X)
    (hJ : Integrable J) (hcS : Continuous S) (hS : Integrable S)
    (hl : ∀ y r, HasDerivAt (fun a : ℝ => J (y + a • w)) (S (y + r • w)) r) :
    (∫ y, S y) = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let g : ℝ × X → ℝ := fun z => S (z.2 + z.1 • w)
  have hg : Continuous g := hcS.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hnorm (r : ℝ) : (∫ y, ‖g (r,y)‖) = ∫ y, ‖S y‖ :=
    integral_add_right_eq_self (fun y => ‖S y‖) (r • w)
  have hshift (H : X → ℝ) (hH : Integrable H) (z : X) : Integrable (fun y => H (y+z)) := by
    let k : X → X := fun y => y + z
    have hp : MeasurePreserving k volume volume := measurePreserving_add_right volume z
    have hm : Integrable H (Measure.map k volume) := by rwa [hp.map_eq]
    change Integrable (H ∘ k) volume
    first
    | exact (integrable_map_measure hm.aestronglyMeasurable hp.measurable.aemeasurable).mp hm
    | exact (hp.integrable_comp hH.aestronglyMeasurable).mpr hH
    | exact (hp.integrable_comp_emb (Homeomorph.addRight z).measurableEmbedding).mpr hH
  have hgi : Integrable g (μ.prod volume) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun r => hshift S hS (r • w)), ?_⟩
    simp only [hnorm]
    change IntegrableOn (fun _ : ℝ => ∫ y, ‖S y‖) (Ioc 0 1) volume
    first
    | exact integrableOn_const (by simp)
    | exact integrableOn_const.mpr (Or.inr (by simp))
    | simp
  have hFTC (y : X) : (∫ r, g (r,y) ∂μ) = J (y+w) - J y := by
    change (∫ r in Ioc (0:ℝ) 1, S (y+r • w)) = _
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    have hc : Continuous (fun r : ℝ => S (y+r • w)) :=
      hcS.comp (continuous_const.add (continuous_id.smul continuous_const))
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 1) (fun r _ => hl y r) (hc.intervalIntegrable 0 1)
  have htr (r : ℝ) : (∫ y, g (r,y)) = ∫ y, S y := integral_add_right_eq_self S _
  have heq := integral_integral_swap (μ := μ) (ν := volume) (f := fun r y => g (r,y)) hgi
  simp only [htr, hFTC] at heq
  rw [integral_sub (hshift J hJ w) hJ, integral_add_right_eq_self, sub_self] at heq
  simpa [μ, Real.volume_Ioc] using heq

theorem slice_budget {ν : ℝ} (w : Fin 3 → X) (J S : Fin 3 → X → ℝ)
    (d e diss flux : X → ℝ)
    (hJ : ∀ i, Integrable (J i)) (hcS : ∀ i, Continuous (S i))
    (hS : ∀ i, Integrable (S i))
    (hl : ∀ i y r, HasDerivAt (fun a : ℝ => J i (y + a • w i)) (S i (y + r • w i)) r)
    (hd : Integrable d) (he : Integrable e) (hdis : Integrable diss) (hf : Integrable flux)
    (hbal : ∀ y, ∑ i, S i y = d y + e y + ν * diss y - flux y) :
    (∫ y, d y) = (∫ y, flux y) - ((∫ y, e y) + ν * ∫ y, diss y) := by
  have hz : (∫ y, ∑ i, S i y) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ => hS i)]
    exact Finset.sum_eq_zero fun i _ => integral_directional_zero (w i) (hJ i) (hcS i) (hS i) (hl i)
  simp_rw [hbal] at hz
  have hνd : Integrable (fun y => ν * diss y) := hdis.const_mul ν
  rw [integral_sub ((hd.add he).add hνd) hf, integral_add (hd.add he) hνd,
    integral_add hd he, integral_const_mul] at hz
  linarith

end GaussianFlux
```
