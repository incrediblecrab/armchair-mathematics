```lean
open Filter Topology in
theorem volterra_strong_of_matched_mass
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (z : ℕ → H) (y : H)
    (hmass : Tendsto (fun n => ‖z n‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2)))
    (htest : Tendsto (fun n => inner ℂ (z n - y) y) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 y) := by
  have hr : Tendsto (fun n => (inner ℂ (z n - y) y).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp htest
  have hsq : Tendsto (fun n => ‖z n - y‖ ^ 2) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => ‖y‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) := tendsto_const_nhds
    have hlim := (hmass.sub hc).sub ((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul hr)
    simp only [sub_self, mul_zero] at hlim
    apply hlim.congr
    intro n
    rw [norm_sub_sq (𝕜 := ℂ), inner_sub_left, Complex.sub_re]
    have hyy : (inner ℂ y y).re = ‖y‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hyy]
    change _ = ‖z n‖ ^ 2 - 2 * (inner ℂ (z n) y).re + ‖y‖ ^ 2
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

open Filter Topology in
theorem volterra_uniform_middle_band_of_strong
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Pj : ℕ → H →L[ℂ] H)
    (hcontr : ∀ j v, ‖Pj j v‖ ≤ ‖v‖)
    (hnest : ∀ j r, j ≤ r → ∀ v, Pj r (Pj j v) = Pj j v)
    (z : ℕ → H) (y : H) (hz : Tendsto z atTop (𝓝 y))
    (hP : Tendsto (fun j => Pj j y) atTop (𝓝 y)) :
    ∀ ε : ℝ, 0 < ε → ∃ J N : ℕ, ∀ j ≥ J, ∀ n ≥ N, ∀ r ≥ j,
      ‖Pj r (z n) - Pj j (z n)‖ < ε := by
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hP _ hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hz _ hδ)
  refine ⟨J, N, fun j hj n hn r hr => ?_⟩
  have hp : ‖y - Pj j y‖ < ε / 4 := by
    simpa only [dist_eq_norm, norm_sub_rev y (Pj j y)] using hJ j hj
  have he : ‖z n - y‖ < ε / 4 := by simpa only [dist_eq_norm] using hN n hn
  have hid : Pj r (z n) - Pj j (z n) =
      (Pj r (z n - y) - Pj j (z n - y)) + Pj r (y - Pj j y) := by
    simp only [map_sub, hnest j r hr]
    abel
  rw [hid]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (‖Pj r (z n - y)‖ + ‖Pj j (z n - y)‖) + ‖Pj r (y - Pj j y)‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (‖z n - y‖ + ‖z n - y‖) + ‖y - Pj j y‖ :=
      add_le_add (add_le_add (hcontr _ _) (hcontr _ _)) (hcontr _ _)
    _ < ε := by linarith
```
