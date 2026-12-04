```lean
open Filter Topology in
theorem volterra_extend_resolvent_tests
    {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (z : ℕ → H) (test : ι → H) (C : ℝ) (hC : 0 < C)
    (hz : ∀ n, ‖z n‖ ≤ C)
    (htest : ∀ i, Tendsto (fun n => inner ℂ (z n) (test i)) atTop (𝓝 0)) :
    ∀ y ∈ (Submodule.span ℂ (Set.range test)).topologicalClosure,
      Tendsto (fun n => inner ℂ (z n) y) atTop (𝓝 0) := by
  let D : Submodule ℂ H :=
    { carrier := {u | Tendsto (fun n => inner ℂ (z n) u) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv
        change Tendsto (fun n => inner ℂ (z n) u) atTop (𝓝 0) at hu
        change Tendsto (fun n => inner ℂ (z n) v) atTop (𝓝 0) at hv
        change Tendsto (fun n => inner ℂ (z n) (u + v)) atTop (𝓝 0)
        simpa only [inner_add_right, add_zero] using hu.add hv
      smul_mem' := by
        intro c u hu
        change Tendsto (fun n => inner ℂ (z n) u) atTop (𝓝 0) at hu
        change Tendsto (fun n => inner ℂ (z n) (c • u)) atTop (𝓝 0)
        simpa only [inner_smul_right, mul_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).mul hu }
  have hspan : Submodule.span ℂ (Set.range test) ≤ D := by
    apply Submodule.span_le.mpr
    rintro u ⟨i, rfl⟩
    exact htest i
  intro y hy
  change y ∈ closure (Submodule.span ℂ (Set.range test) : Set H) at hy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp hy ((ε / 2) / C)
    (div_pos (half_pos hε) hC)
  have he : ‖y - p‖ < (ε / 2) / C := by
    rw [← dist_eq_norm]
    simpa only [dist_comm] using hd
  have he' : C * ‖y - p‖ < ε / 2 := by
    simpa only [mul_comm] using (lt_div_iff₀ hC).mp he
  have htestp : Tendsto (fun n => inner ℂ (z n) p) atTop (𝓝 0) := hspan hp
  filter_upwards [Metric.tendsto_nhds.mp htestp (ε / 2) (half_pos hε)] with n hn
  rw [dist_zero_right] at hn ⊢
  calc
    ‖inner ℂ (z n) y‖ = ‖inner ℂ (z n) (y - p) + inner ℂ (z n) p‖ := by
      rw [inner_sub_right, sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ C * ‖y - p‖ + ‖inner ℂ (z n) p‖ := by
      exact add_le_add ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hz n) (norm_nonneg _))) le_rfl
    _ < ε := by linarith

#check norm_sub_sq
#check norm_sub_sq_real
#check tendsto_iff_norm_sub_tendsto_zero
#check Real.continuous_sqrt
#check Real.sqrt_sq
#check Complex.continuous_re
#check inner_self_eq_norm_sq_to_K
```
