```lean
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

theorem force_zoom_bound {f : E₃ → ℝ → E₃} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T S r : ℝ) (x₀ y : E₃) (s : ℝ),
      0 < r → -S ≤ s → r ^ 2 * S ≤ T →
      ‖r ^ 3 • f (x₀ + r • y) (T + r ^ 2 * s)‖ ≤ C * r ^ 3 := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  have hb (x : E₃) (t : ℝ) (ht : 0 ≤ t) : ‖f x t‖ ≤ C := by
    simpa using hC x t ht
  refine ⟨C, (norm_nonneg _).trans (hb 0 0 le_rfl), ?_⟩
  intro T S r x₀ y s hr hs hTS
  have ht : 0 ≤ T + r ^ 2 * s := by
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ S + s by linarith)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le 3), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb _ _ ht) (pow_nonneg hr.le 3)

#check Metric.tendstoUniformlyOn_iff
#check tendsto_order
#check self_mem_nhdsWithin
```
