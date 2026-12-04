```lean
open Filter Topology

theorem flag_core_equilibration_no_separation
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : Set H) (hD : Dense D) (Q : ℕ → H →L[ℂ] H) (s : ℕ → ℝ)
    (hQ : ∀ n x, ‖Q n x‖ ≤ ‖x‖) (hs : ∀ n, 0 ≤ s n ∧ s n ≤ 1)
    (hcore : ∀ y ∈ D,
      Tendsto (fun n => ‖Q n y‖ - s n * ‖y‖) atTop (𝓝 0))
    (b : H) (hb : b ≠ 0) (hb0 : Tendsto (fun n => Q n b) atTop (𝓝 0)) :
    ∀ a : H, Tendsto (fun n => Q n a) atTop (𝓝 0) := by
  have hall (x : H) :
      Tendsto (fun n => ‖Q n x‖ - s n * ‖x‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨y, hy, hyx⟩ :=
      Metric.mem_closure_iff.mp (hD x) (ε / 4) (by positivity)
    have hxy : ‖x - y‖ < ε / 4 := by
      rw [← dist_eq_norm]
      first | exact hyx | exact (dist_comm _ _).le.trans_lt hyx
    filter_upwards [Metric.tendsto_nhds.mp (hcore y hy) (ε / 2) (half_pos hε)]
      with n hn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    have h₁ : |‖Q n x‖ - ‖Q n y‖| ≤ ‖x - y‖ := calc
      _ ≤ ‖Q n x - Q n y‖ := abs_norm_sub_norm_le _ _
      _ = ‖Q n (x - y)‖ := by rw [map_sub]
      _ ≤ _ := hQ n _
    have h₂ : |s n * (‖x‖ - ‖y‖)| ≤ ‖x - y‖ := calc
      _ = s n * |‖x‖ - ‖y‖| := by rw [abs_mul, abs_of_nonneg (hs n).1]
      _ ≤ 1 * ‖x - y‖ :=
        mul_le_mul (hs n).2 (abs_norm_sub_norm_le x y) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
    obtain ⟨hl₁, hu₁⟩ := abs_le.mp h₁
    obtain ⟨hl₂, hu₂⟩ := abs_le.mp h₂
    obtain ⟨hl₃, hu₃⟩ := abs_lt.mp hn
    apply abs_lt.mpr
    constructor <;> linarith
  have hsb : Tendsto (fun n => s n * ‖b‖) atTop (𝓝 0) := by
    simpa using hb0.norm.sub (hall b)
  have hs0 : Tendsto s atTop (𝓝 0) := by
    simpa [(norm_pos_iff.mpr hb).ne'] using hsb.div_const ‖b‖
  intro a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using (hall a).add (hs0.mul_const ‖a‖)
```
