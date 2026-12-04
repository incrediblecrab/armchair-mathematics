```lean
private abbrev X := EuclideanSpace ℝ (Fin 3)

private theorem force_separated {f : X → ℝ → X} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t →
      ‖f x t‖ ≤ C / (1 + ‖x‖)^2 / (1 + t)^2 := by
  obtain ⟨C, h⟩ := hf.decay 0 4
  have h₄ (x : X) (t : ℝ) (ht : 0 ≤ t) :
      ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^4 := by
    simpa using h x t ht
  have hC : 0 ≤ C :=
    (norm_nonneg (f 0 0)).trans (by simpa using h₄ 0 0 le_rfl)
  refine ⟨C, hC, fun x t ht => (h₄ x t ht).trans ?_⟩
  rw [div_div]
  apply div_le_div_of_nonneg_left hC (by positivity)
  calc
    (1 + ‖x‖)^2 * (1 + t)^2 = ((1 + ‖x‖) * (1 + t))^2 := by ring
    _ ≤ ((1 + ‖x‖ + t)^2)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) ht,
        sq_nonneg ‖x‖, sq_nonneg t]
    _ = _ := by ring

#find Integrable (fun x : _ => (1 + ‖x‖) ^ (_ : ℝ)) _
#find Integrable (fun x : _ => (1 + ‖x‖)⁻¹ ^ (_ : ℕ)) _
#check MeasureTheory.Measure.HasTemperateGrowth
#check integral_prod_left
#check StronglyMeasurable.integral_prod_left'
#check StronglyMeasurable.integral_prod_right'
#check Integrable.mono'
#check MemLp.of_le
#check memLp_two_iff_integrable_sq_norm
#check integrableOn_Ioi_rpow_of_lt
#check norm_iteratedFDerivWithin_zero
```
