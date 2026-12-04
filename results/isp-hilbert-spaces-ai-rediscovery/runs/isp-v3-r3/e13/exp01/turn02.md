```lean
open Filter Topology in
theorem invariant_of_asymptotic_moment_separator
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x : ℕ → H) (a y : H) (hy : y ≠ 0)
    (C δ : ℝ) (hδ : 0 < δ) (hx : ∀ n, ‖x n‖ ≤ C)
    (ha : ∀ n, δ ≤ ‖inner ℂ a (x n)‖)
    (hmom : ∀ k : ℕ, Tendsto
      (fun n => inner ℂ y (((T : H → H)^[k]) (x n))) atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  let D : Submodule ℂ H :=
    { carrier := {z | Tendsto (fun n => inner ℂ z (x n)) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        change Tendsto (fun n => inner ℂ v (x n)) atTop (𝓝 0) at hv
        change Tendsto (fun n => inner ℂ w (x n)) atTop (𝓝 0) at hw
        change Tendsto (fun n => inner ℂ (v + w) (x n)) atTop (𝓝 0)
        simpa only [inner_add_left, add_zero] using hv.add hw
      smul_mem' := by
        intro c v hv
        change Tendsto (fun n => inner ℂ v (x n)) atTop (𝓝 0) at hv
        change Tendsto (fun n => inner ℂ (c • v) (x n)) atTop (𝓝 0)
        simpa only [inner_smul_left, mul_zero] using
          (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => (starRingEnd ℂ) c) atTop
              (𝓝 ((starRingEnd ℂ) c))).mul hv }
  have hpair (k : ℕ) (z : H) :
      inner ℂ (((T.adjoint : H → H)^[k]) y) z =
        inner ℂ y (((T : H → H)^[k]) z) := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (T.adjoint : H → H),
        T.adjoint_inner_left, ih, Function.iterate_succ_apply]
  have hspan : orbitSpan T.adjoint y ≤ D := by
    apply Submodule.span_le.mpr
    rintro z ⟨k, rfl⟩
    change Tendsto (fun n => inner ℂ (((T.adjoint : H → H)^[k]) y) (x n)) atTop (𝓝 0)
    simpa only [hpair] using hmom k
  have hgap (z : H) (hz : z ∈ D) : δ ≤ ‖a - z‖ * C := by
    change Tendsto (fun n => inner ℂ z (x n)) atTop (𝓝 0) at hz
    have hl : Tendsto (fun n => ‖a - z‖ * C + ‖inner ℂ z (x n)‖)
        atTop (𝓝 (‖a - z‖ * C)) := by
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ‖a - z‖ * C) atTop (𝓝 (‖a - z‖ * C))).add hz.norm
    apply ge_of_tendsto hl
    apply Eventually.of_forall
    intro n
    calc
      δ ≤ ‖inner ℂ a (x n)‖ := ha n
      _ = ‖inner ℂ (a - z) (x n) + inner ℂ z (x n)‖ := by
        rw [inner_sub_left, sub_add_cancel]
      _ ≤ ‖inner ℂ (a - z) (x n)‖ + ‖inner ℂ z (x n)‖ := norm_add_le _ _
      _ ≤ ‖a - z‖ * C + ‖inner ℂ z (x n)‖ :=
        add_le_add_left ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _))) _
  let K := orbitClosure T.adjoint y
  have hproper : K ≠ ⊤ := by
    intro heq
    have hm : a ∈ K := by rw [heq]; trivial
    have hs : (orbitSpan T.adjoint y : Set H) ⊆ {z : H | δ ≤ ‖a - z‖ * C} :=
      fun z hz => hgap z (hspan hz)
    have hc : IsClosed {z : H | δ ≤ ‖a - z‖ * C} :=
      isClosed_le continuous_const (by fun_prop)
    have hh : δ ≤ ‖a - a‖ * C := closure_minimal hs hc hm
    exact hδ.not_ge (by simpa using hh)
  haveI : IsClosed (K : Set H) := orbitClosure_closed _ _
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  refine ⟨Kᗮ, K.isClosed_orthogonal,
    fun h => hproper (Submodule.orthogonal_eq_bot_iff.mp h), ?_, ?_⟩
  · intro h
    have hm : y ∈ K := iterate_mem_orbitClosure T.adjoint y 0
    rw [(K.orthogonal_eq_top_iff).mp h] at hm
    exact hy (by simpa using hm)
  · intro z hz
    apply (K.mem_orthogonal _).mpr
    intro w hw
    rw [← T.adjoint_inner_left]
    exact (K.mem_orthogonal _).mp hz _ (orbitClosure_invariant T.adjoint y hw)
```
