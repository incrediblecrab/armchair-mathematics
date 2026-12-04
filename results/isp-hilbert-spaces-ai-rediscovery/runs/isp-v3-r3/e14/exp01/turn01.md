```lean
open Filter Topology in
theorem invariant_of_moving_dual_moments
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (z : ℕ → H) (x u : H) (hx : x ≠ 0)
    (hz : Tendsto z atTop (𝓝 x)) (f : ℕ → H →L[ℂ] ℂ)
    (hf : ∀ n v, ‖f n v‖ ≤ ‖v‖)
    (δ : ℝ) (hδ : 0 < δ) (hu : ∀ n, δ ≤ ‖f n u‖)
    (hm : ∀ k : ℕ, Tendsto (fun n => f n (((T : H → H)^[k]) (z n)))
      atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ v ∈ M, T v ∈ M := by
  let D : Submodule ℂ H :=
    { carrier := {v | Tendsto (fun n => f n v) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change Tendsto (fun n => f n a) atTop (𝓝 0) at ha
        change Tendsto (fun n => f n b) atTop (𝓝 0) at hb
        simpa only [map_add, add_zero] using ha.add hb
      smul_mem' := by
        intro c a ha
        change Tendsto (fun n => f n a) atTop (𝓝 0) at ha
        simpa only [map_smul, smul_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).smul ha }
  have hspan : orbitSpan T x ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    let A := (T : H → H)^[k]
    have hAz : Tendsto (fun n => A (z n)) atTop (𝓝 (A x)) :=
      ((T.continuous.iterate k).tendsto x).comp hz
    have herr : Tendsto (fun n => ‖A x - A (z n)‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => A x) atTop (𝓝 (A x))).sub hAz).norm
    change Tendsto (fun n => f n (A x)) atTop (𝓝 0)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) ?_
      (show Tendsto (fun n => ‖A x - A (z n)‖ + ‖f n (A (z n))‖) atTop (𝓝 0)
        by simpa using herr.add (hm k).norm)
    intro n
    calc
      ‖f n (A x)‖ = ‖f n (A x - A (z n)) + f n (A (z n))‖ := by
        rw [map_sub, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (hf n _) _)
  have hfar : (orbitSpan T x : Set H) ⊆ {v : H | δ ≤ ‖u - v‖} := by
    intro v hv
    have hfv : Tendsto (fun n => f n v) atTop (𝓝 0) := hspan hv
    have hl : Tendsto (fun n => ‖u - v‖ + ‖f n v‖) atTop (𝓝 ‖u - v‖) := by
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ‖u - v‖) atTop (𝓝 ‖u - v‖)).add hfv.norm
    apply ge_of_tendsto hl
    apply Eventually.of_forall
    intro n
    calc
      δ ≤ ‖f n u‖ := hu n
      _ = ‖f n (u - v) + f n v‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (hf n _) _)
  apply (exists_invariant_iff_exists_noncyclic T).mpr
  refine ⟨x, hx, fun heq => ?_⟩
  have hmemb : u ∈ orbitClosure T x := by rw [heq]; trivial
  have hc : IsClosed {v : H | δ ≤ ‖u - v‖} :=
    isClosed_le continuous_const (by fun_prop)
  have hh : δ ≤ ‖u - u‖ := closure_minimal hfar hc hmemb
  exact hδ.not_ge (by simpa using hh)

#check IsCompact.tendsto_subseq
#check Filter.tendsto_atTop.1
#check tendsto_one_div_add_atTop_nhds_zero_nat
```
