```lean
open MeasureTheory Set
open scoped ENNReal

namespace ProductGrid

noncomputable def spend {Ω E L : Type*} [Fintype L]
    (B : Set E) (obs : L → Ω → E) (w : L → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑ l, (obs l ⁻¹' B).indicator (fun _ => w l) ω

theorem measurable_spend {Ω E L : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype L] {B : Set E} (hB : MeasurableSet B) (obs : L → Ω → E)
    (ho : ∀ l, Measurable (obs l)) (w : L → ℝ≥0∞) :
    Measurable (spend B obs w) := by
  unfold spend
  fun_prop (disch := exact hB.preimage (ho _))

theorem integral_spend_le {Ω E L : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype L] (μ : Measure Ω) (ν : Measure E)
    (B : Set E) (hB : MeasurableSet B) (R : L → Set E)
    (hR : ∀ l, MeasurableSet (R l)) (hd : Pairwise (Disjoint on R))
    (obs : L → Ω → E) (ho : ∀ l, Measurable (obs l)) (w : L → ℝ≥0∞)
    (hlaw : ∀ l, w l • μ.map (obs l) = ν.restrict (R l)) :
    (∫⁻ ω, spend B obs w ω ∂μ) ≤ ν B := by
  classical
  let D := fun l => B ∩ R l
  have he (l : L) : (∫⁻ ω, (obs l ⁻¹' B).indicator (fun _ => w l) ω ∂μ) = ν (D l) := by
    rw [lintegral_indicator (hB.preimage (ho l)), lintegral_const, Measure.restrict_apply_univ]
    change w l * μ (obs l ⁻¹' B) = ν (B ∩ R l)
    rw [← Measure.map_apply (ho l) hB, ← Measure.restrict_apply hB, ← hlaw l]
    rfl
  have hd' : ((Finset.univ : Finset L) : Set L).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (hd hij).mono inter_subset_right inter_subset_right
  calc
    _ = ∑ l, ν (D l) := by
      unfold spend
      rw [lintegral_finsetSum _ (fun l _ => measurable_const.indicator (hB.preimage (ho l)))]
      simp only [he]
    _ = ν (⋃ l ∈ (Finset.univ : Finset L), D l) :=
      (measure_biUnion_finset hd' (fun l _ => hB.inter (hR l))).symm
    _ ≤ _ := measure_mono (by simp [D, iUnion_subset_iff])

noncomputable def cellLaw (S : Set ℝ) : Measure ℝ :=
  (volume S)⁻¹ • volume.restrict S

theorem cellLaw_prob {S : Set ℝ} (h0 : volume S ≠ 0) (ht : volume S ≠ ⊤) :
    IsProbabilityMeasure (cellLaw S) := by
  constructor
  simp [cellLaw, smul_apply, smul_eq_mul, h0, ht]

theorem cellLaw_cancel {S : Set ℝ} (h0 : volume S ≠ 0) (ht : volume S ≠ ⊤) :
    volume S • cellLaw S = volume.restrict S := by
  simp [cellLaw, smul_smul, h0, ht]

#check Measure.prod_smul_left
#check Measure.prod_smul_right
#check Measure.smul_prod
#check Measure.prod_smul
#check MeasurePreserving.id
#check Filter.EventuallyLE
#check ae_restrict_mem
#check MeasurePreserving.ae
#check MeasurePreserving.ae_iff
#check ae_all_iff
#check lintegral_add_left
#check Measurable.finset_sum
#check Finset.measurable_fun_sum
#check ENNReal.mul_inv_cancel
#check ENNReal.inv_mul_cancel
#check Set.disjoint_prod
#check Set.disjoint_prod_left
#check Set.disjoint_prod_right
#check Measure.volume_eq_prod
#check MeasureTheory.volume_prod
end ProductGrid
```
