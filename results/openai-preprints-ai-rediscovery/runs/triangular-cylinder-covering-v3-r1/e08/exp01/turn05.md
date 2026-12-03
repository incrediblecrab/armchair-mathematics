```lean
open scoped ENNReal

theorem corner_anchor_transfer (a b c d e f : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    let E₁ := a+b+d-1
    let E₂ := a+c+e-1
    let E₃ := b+c+f-1
    let E₄ := d+e+f-1
    let P₀ := max E₁ 0 + max E₂ 0 + max E₃ 0 + max E₄ 0
    let N₀ := max (-E₁) 0 + max (-E₂) 0 + max (-E₃) 0 + max (-E₄) 0
    let H := fun m n p : ℝ =>
      |a-m| + |b-n| + |c-p| + |d-p| + |e-n| + |f-m|
    let J := 2 * (|a-f| + |b-e| + |c-d|)
    2 * (J + min (H 1 0 0) (min (H 0 1 0) (H 0 0 1))) ≤ 9*P₀ + 3*N₀ := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> norm_num

theorem corner_window_kernel_bound (z : ℝ) :
    (∫⁻ q : ℝ in Ioc (4*z) (8*z), ENNReal.ofReal (1/q)) ≤ 1 := by
  by_cases hz : 0 < z
  · have hp : 0 < 4*z := by linarith
    calc
      _ ≤ ∫⁻ _ : ℝ in Ioc (4*z) (8*z), ENNReal.ofReal (1/(4*z)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with q hq
        exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hp hq.1.le)
      _ = 1 := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
          ← ENNReal.ofReal_mul (by positivity)]
        have hh : 1/(4*z)*(8*z-4*z) = 1 := by field_simp; ring
        rw [hh, ENNReal.ofReal_one]
  · have h : 8*z ≤ 4*z := by linarith
    simp [Ioc_eq_empty h]
```
