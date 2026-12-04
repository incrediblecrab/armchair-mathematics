```lean
open Filter Topology

theorem compression_limit_invariant
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (A Q : ℕ → H →L[ℂ] H) (a b : H) (hb : b ≠ 0)
    (C δ : ℝ) (hδ : 0 < δ)
    (hA : ∀ z, Tendsto (fun n => A n z) atTop (𝓝 (T.adjoint z)))
    (hQ : ∀ n z, ‖Q n z‖ ≤ ‖z‖)
    (hstep : ∀ n z, ‖Q n (A n z)‖ ≤ C * ‖Q n z‖)
    (ha : ∀ n, δ ≤ ‖Q n a‖)
    (hsmall : Tendsto (fun n => Q n b) atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let D : Submodule ℂ H :=
    { carrier := {z | Tendsto (fun n => Q n z) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change Tendsto (fun n => Q n x) atTop (𝓝 0) at hx
        change Tendsto (fun n => Q n y) atTop (𝓝 0) at hy
        change Tendsto (fun n => Q n (x + y)) atTop (𝓝 0)
        simpa only [map_add, add_zero] using hx.add hy
      smul_mem' := by
        intro c x hx
        change Tendsto (fun n => Q n x) atTop (𝓝 0) at hx
        change Tendsto (fun n => Q n (c • x)) atTop (𝓝 0)
        simpa only [map_smul, smul_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).smul hx }
  have hi (z : H) (hz : z ∈ D) : T.adjoint z ∈ D := by
    change Tendsto (fun n => Q n z) atTop (𝓝 0) at hz
    change Tendsto (fun n => Q n (T.adjoint z)) atTop (𝓝 0)
    have he : Tendsto (fun n => ‖T.adjoint z - A n z‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => T.adjoint z) atTop (𝓝 (T.adjoint z))).sub (hA z)).norm
    have hl : Tendsto (fun n => ‖T.adjoint z - A n z‖ + C * ‖Q n z‖)
        atTop (𝓝 0) := by
      simpa using he.add ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul hz.norm)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) ?_ hl
    intro n
    calc
      ‖Q n (T.adjoint z)‖ = ‖Q n (T.adjoint z - A n z) + Q n (A n z)‖ := by
        rw [map_sub, sub_add_cancel]
      _ ≤ ‖Q n (T.adjoint z - A n z)‖ + ‖Q n (A n z)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hQ n (T.adjoint z - A n z)) (hstep n z)
  have hspan : orbitSpan T.adjoint b ≤ D := by
    apply Submodule.span_le.mpr
    rintro z ⟨k, rfl⟩
    change ((T.adjoint : H → H)^[k]) b ∈ D
    induction k with
    | zero => exact hsmall
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hi _ ih
  have hgap (z : H) (hz : z ∈ D) : δ ≤ ‖a - z‖ := by
    change Tendsto (fun n => Q n z) atTop (𝓝 0) at hz
    have hl : Tendsto (fun n => ‖a - z‖ + ‖Q n z‖) atTop (𝓝 ‖a - z‖) := by
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ‖a - z‖) atTop (𝓝 ‖a - z‖)).add hz.norm
    apply ge_of_tendsto hl
    apply Eventually.of_forall
    intro n
    calc
      δ ≤ ‖Q n a‖ := ha n
      _ = ‖Q n (a - z) + Q n z‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖Q n (a - z)‖ + ‖Q n z‖ := norm_add_le _ _
      _ ≤ ‖a - z‖ + ‖Q n z‖ := add_le_add (hQ n (a - z)) le_rfl
  let K := orbitClosure T.adjoint b
  have hproper : K ≠ ⊤ := by
    intro heq
    have hm : a ∈ K := by rw [heq]; trivial
    have hs : (orbitSpan T.adjoint b : Set H) ⊆ {z : H | δ ≤ ‖a - z‖} :=
      fun z hz => hgap z (hspan hz)
    have hc : IsClosed {z : H | δ ≤ ‖a - z‖} :=
      isClosed_le continuous_const (by fun_prop)
    have hh : δ ≤ ‖a - a‖ := closure_minimal hs hc hm
    exact hδ.not_ge (by simpa using hh)
  haveI : IsClosed (K : Set H) := orbitClosure_closed _ _
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  refine ⟨Kᗮ, K.isClosed_orthogonal,
    fun h => hproper (Submodule.orthogonal_eq_bot_iff.mp h), ?_, ?_⟩
  · intro h
    have hm : b ∈ K := iterate_mem_orbitClosure T.adjoint b 0
    rw [(K.orthogonal_eq_top_iff).mp h] at hm
    exact hb (by simpa using hm)
  · intro x hx
    apply (K.mem_orthogonal _).mpr
    intro z hz
    rw [← T.adjoint_inner_left]
    exact (K.mem_orthogonal _).mp hx _ (orbitClosure_invariant T.adjoint b hz)
```
