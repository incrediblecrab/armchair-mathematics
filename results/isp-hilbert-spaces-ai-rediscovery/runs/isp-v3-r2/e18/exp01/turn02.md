```lean
open Filter Topology

theorem invariant_of_separating_gram_energies
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (D : ℕ → H →L[ℂ] H)
    (hD : ∀ j (z : H), ‖D j z‖ ≤ ‖z‖)
    (hT : ∀ j (z : H), ‖D j (T z)‖ ≤ ‖D j z‖)
    (x y : H) (hx : x ≠ 0)
    (hzero : Tendsto (fun j => ‖D j x‖ ^ 2) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hy : ∀ j, c ≤ ‖D j y‖ ^ 2) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  let M : Submodule ℂ H :=
    { carrier := {z | Tendsto (fun j => D j z) atTop (𝓝 0)}
      zero_mem' := by
        change Tendsto (fun j => D j 0) atTop (𝓝 0)
        simpa only [map_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
      add_mem' := by
        intro a b ha hb
        change Tendsto (fun j => D j a) atTop (𝓝 0) at ha
        change Tendsto (fun j => D j b) atTop (𝓝 0) at hb
        change Tendsto (fun j => D j (a + b)) atTop (𝓝 0)
        simpa only [map_add, zero_add] using ha.add hb
      smul_mem' := by
        intro s a ha
        change Tendsto (fun j => D j a) atTop (𝓝 0) at ha
        change Tendsto (fun j => D j (s • a)) atTop (𝓝 0)
        have hs : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
        simpa only [map_smul, smul_zero] using hs.smul ha }
  have hcl : closure (M : Set H) ⊆ (M : Set H) := by
    intro z hz
    change Tendsto (fun j => D j z) atTop (𝓝 0)
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨v, hv, hzv⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (half_pos hε)
    change Tendsto (fun j => D j v) atTop (𝓝 0) at hv
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (ε / 2) (half_pos hε)
    refine ⟨N, fun j hj => ?_⟩
    have hvj := hN j hj
    rw [dist_zero_right] at hvj ⊢
    rw [dist_eq_norm] at hzv
    have hd := hD j (z - v)
    rw [map_sub] at hd
    calc
      ‖D j z‖ ≤ ‖D j z - D j v‖ + ‖D j v‖ := by
        simpa only [sub_add_cancel] using norm_add_le (D j z - D j v) (D j v)
      _ < ε := by linarith
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · have heq : closure (M : Set H) = (M : Set H) :=
      Set.Subset.antisymm hcl subset_closure
    rw [← heq]
    exact isClosed_closure
  · intro hb
    have hxM : x ∈ M := by
      change Tendsto (fun j => D j x) atTop (𝓝 0)
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [sub_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hzero.sqrt
    rw [hb] at hxM
    exact hx (by simpa using hxM)
  · intro ht
    have hyM : y ∈ M := by simp [ht]
    change Tendsto (fun j => D j y) atTop (𝓝 0) at hyM
    have hp : Tendsto (fun j => ‖D j y‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa using hyM.norm.pow 2
    obtain ⟨j, hj⟩ := (hp.eventually (gt_mem_nhds hc)).exists
    exact (hy j).not_gt hj
  · intro z hz
    change Tendsto (fun j => D j z) atTop (𝓝 0) at hz
    change Tendsto (fun j => D j (T z)) atTop (𝓝 0)
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz ε hε
    refine ⟨N, fun j hj => ?_⟩
    rw [dist_zero_right]
    exact (hT j z).trans_lt (by simpa only [dist_zero_right] using hN j hj)
```
