```lean
open Filter Topology

theorem strong_limit_cut_criterion
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (A : ℕ → H →L[ℂ] H) (F : ℕ → Submodule ℂ H)
    (u : ℕ → H) (x h : H) {C δ : ℝ}
    (hA : ∀ v, Tendsto (fun j => A j v) atTop (𝓝 (T v)))
    (hb : ∀ j v, ‖A j v‖ ≤ C * ‖v‖)
    (hinv : ∀ j v, v ∈ F j → A j v ∈ F j)
    (hu : ∀ j, u j ∈ F j) (hux : Tendsto u atTop (𝓝 x)) (hx : x ≠ 0)
    (hδ : 0 < δ) (hpin : ∀ j v, v ∈ F j → δ ≤ ‖h - v‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ v ∈ M, T v ∈ M := by
  let S : Submodule ℂ H :=
    { carrier := {v | ∃ f : ℕ → H, (∀ j, f j ∈ F j) ∧ Tendsto f atTop (𝓝 v)}
      zero_mem' := ⟨fun _ => 0, fun j => (F j).zero_mem, tendsto_const_nhds⟩
      add_mem' := by
        rintro v w ⟨f, hf, hfv⟩ ⟨g, hg, hgw⟩
        exact ⟨fun j => f j + g j, fun j => (F j).add_mem (hf j) (hg j), hfv.add hgw⟩
      smul_mem' := by
        rintro a v ⟨f, hf, hfv⟩
        exact ⟨fun j => a • f j, fun j => (F j).smul_mem a (hf j), hfv.const_smul a⟩ }
  have hTS (v : H) (hv : v ∈ S) : T v ∈ S := by
    obtain ⟨f, hf, hfv⟩ := hv
    refine ⟨fun j => A j (f j), fun j => hinv j _ (hf j), ?_⟩
    have herr : Tendsto (fun j => A j (f j - v)) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      apply squeeze_zero (fun j => norm_nonneg _) (fun j => hb j (f j - v))
      simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hfv).const_mul C
    simpa only [map_sub, sub_add_cancel, zero_add] using herr.add (hA v)
  let M := S.topologicalClosure
  have hM : IsClosed (M : Set H) := isClosed_closure
  have hSM : S ≤ M := subset_closure
  have hpre : (S : Set H) ⊆ T ⁻¹' (M : Set H) := fun v hv => hSM (hTS v hv)
  have hTM : (M : Set H) ⊆ T ⁻¹' (M : Set H) :=
    closure_minimal hpre (hM.preimage T.continuous)
  have hG : IsClosed {v : H | δ ≤ ‖h - v‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  have hSG : (S : Set H) ⊆ {v : H | δ ≤ ‖h - v‖} := by
    rintro v ⟨f, hf, hfv⟩
    exact hG.mem_of_tendsto hfv (Filter.Eventually.of_forall fun j => hpin j _ (hf j))
  have hMG : (M : Set H) ⊆ {v : H | δ ≤ ‖h - v‖} := closure_minimal hSG hG
  refine ⟨M, hM, ?_, ?_, fun v hv => hTM hv⟩
  · have hxM : x ∈ M := hSM (show x ∈ S from ⟨u, hu, hux⟩)
    intro he
    exact hx (by simpa only [he, Submodule.mem_bot] using hxM)
  · intro he
    have hhM : h ∈ M := by simp [he]
    have hh : δ ≤ ‖h - h‖ := hMG hhM
    exact hδ.not_ge (by simpa using hh)

-- On a cut F_j contained in ran P_j, the compression acts as P_j T.
-- Strong exhaustiveness suffices; no operator-norm leakage bound is needed.
theorem exhaustive_compression_cut_criterion
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (P₀ : ℕ → H →L[ℂ] H) (F : ℕ → Submodule ℂ H)
    (u : ℕ → H) (x h : H) {δ : ℝ}
    (hP : ∀ v, Tendsto (fun j => P₀ j v) atTop (𝓝 v))
    (hb : ∀ j v, ‖P₀ j v‖ ≤ ‖v‖)
    (hinv : ∀ j v, v ∈ F j → P₀ j (T v) ∈ F j)
    (hu : ∀ j, u j ∈ F j) (hux : Tendsto u atTop (𝓝 x)) (hx : x ≠ 0)
    (hδ : 0 < δ) (hpin : ∀ j v, v ∈ F j → δ ≤ ‖h - v‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ v ∈ M, T v ∈ M :=
  strong_limit_cut_criterion T (fun j => P₀ j * T) F u x h
    (C := ‖T‖) (fun v => hP (T v)) (fun j v => (hb j (T v)).trans (T.le_opNorm v))
    hinv hu hux hx hδ hpin
```
