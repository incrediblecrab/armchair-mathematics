```lean
open MeasureTheory Set

namespace AnnularTest

open scoped RealInnerProductSpace

abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def sliceNorm (a : X → X) : ℝ :=
  Real.sqrt (∫ x, ‖a x‖ ^ 2)

theorem uniform_slice_bound {ν u₀ f v p} (h : NSGlobalSol ν u₀ f v p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, sliceNorm (v · t) ≤ M := by
  obtain ⟨E, hE⟩ := h.bounded_energy
  exact ⟨Real.sqrt E, Real.sqrt_nonneg _, fun t ht => Real.sqrt_le_sqrt (hE t ht).le⟩

theorem product_bound {a b : X → X}
    (ha : MemLp (fun x => ‖a x‖) 2) (hb : MemLp (fun x => ‖b x‖) 2) :
    (∫ x, ‖a x‖ * ‖b x‖) ≤ sliceNorm a * sliceNorm b := by
  have hp : (2 : ℝ).HolderConjugate 2 := by
    first | exact Real.HolderConjugate.two_two | exact? 
  have h := integral_mul_norm_le_Lp_mul_Lq hp
    (f := fun x => ‖a x‖) (g := fun x => ‖b x‖)
    (by simpa using ha) (by simpa using hb)
  simpa [sliceNorm, Real.sqrt_eq_rpow, Real.rpow_ofNat, one_div] using h

theorem stress_pointwise (a b : X) (A : X →L[ℝ] X) :
    |⟪a, A a⟫_ℝ - ⟪b, A b⟫_ℝ| ≤ ‖A‖ * ((‖a‖ + ‖b‖) * ‖a - b‖) := by
  have he : ⟪a, A a⟫_ℝ - ⟪b, A b⟫_ℝ =
      ⟪a, A (a - b)⟫_ℝ + ⟪a - b, A b⟫_ℝ := by
    rw [map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [he]
  calc
    _ ≤ |⟪a, A (a - b)⟫_ℝ| + |⟪a - b, A b⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖a‖ * ‖A (a - b)‖ + ‖a - b‖ * ‖A b‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖a‖ * (‖A‖ * ‖a - b‖) + ‖a - b‖ * (‖A‖ * ‖b‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
    _ = _ := by ring

#check integral_mono_of_nonneg
#check integral_mono_of_nonneg_ae
#check MeasureTheory.Integrable.mono'
#check MeasureTheory.integral_congr_ae
#check MeasureTheory.MemLp.of_norm
#check MeasureTheory.MemLp.sub
#check MeasureTheory.integral_const_mul
#check intervalIntegral.integral_exp_mul
#check intervalIntegral.integral_add_adjacent_intervals
#check intervalIntegral.integral_const
#check exists_nat_ge

end AnnularTest
```
