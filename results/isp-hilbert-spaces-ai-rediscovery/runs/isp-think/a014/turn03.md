```lean
open Filter Topology in
/-- Moving separators suffice if each observed power has relatively compact
range along the trials. The observation `Q` need not itself be compact. -/
theorem invariant_of_precompact_observed_moments
    {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : H →L[ℂ] H) (Q : H →L[ℂ] E)
    (x : ℕ → H) (g : ℕ → E →L[ℂ] ℂ) (a b : H) (δ : ℝ) (hδ : 0 < δ)
    (hx : ∀ n, ‖x n‖ ≤ 1) (hg : ∀ n z, ‖g n z‖ ≤ ‖z‖)
    (ha : ∀ n, δ ≤ ‖inner ℂ (x n) a‖) (hb : ∀ n, δ ≤ ‖g n (Q b)‖)
    (hc : ∀ k : ℕ, IsCompact (closure (Set.range fun n : ℕ =>
      Q (((T : H → H)^[k]) (x n)))))
    (hm : ∀ k : ℕ, Tendsto (fun n => g n (Q (((T : H → H)^[k]) (x n))))
      atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ y ∈ M, T y ∈ M := by
  classical
  have separate {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
      (p : ℕ → Z →L[ℂ] ℂ) (v : Z) (hp : ∀ n z, ‖p n z‖ ≤ ‖z‖)
      (hv : ∀ n, δ ≤ ‖p n v‖) :
      ∃ f : Z →L[ℂ] ℂ, f v = 1 ∧ ∀ z : Z,
        Tendsto (fun n => p n z) atTop (𝓝 0) → f z = 0 := by
    let S : Submodule ℂ Z :=
      { carrier := {z | Tendsto (fun n => p n z) atTop (𝓝 0)}
        zero_mem' := by simp
        add_mem' := by
          intro y z hy hz
          change Tendsto (fun n => p n y) atTop (𝓝 0) at hy
          change Tendsto (fun n => p n z) atTop (𝓝 0) at hz
          change Tendsto (fun n => p n (y + z)) atTop (𝓝 0)
          simpa only [map_add, add_zero] using hy.add hz
        smul_mem' := by
          intro c z hz
          change Tendsto (fun n => p n z) atTop (𝓝 0) at hz
          change Tendsto (fun n => p n (c • z)) atTop (𝓝 0)
          have h : Tendsto (fun n => c * p n z) atTop (𝓝 (c * 0)) :=
            tendsto_const_nhds.mul hz
          simpa only [map_smul, smul_eq_mul, mul_zero] using h }
    have hfar : (S : Set Z) ⊆ {z : Z | δ ≤ ‖v - z‖} := by
      intro z hz
      change Tendsto (fun n => p n z) atTop (𝓝 0) at hz
      have hl : Tendsto (fun n => ‖v - z‖ + ‖p n z‖) atTop
          (𝓝 (‖v - z‖ + ‖(0 : ℂ)‖)) := tendsto_const_nhds.add hz.norm
      have hbound (n : ℕ) : δ ≤ ‖v - z‖ + ‖p n z‖ := calc
        δ ≤ ‖p n v‖ := hv n
        _ = ‖p n (v - z) + p n z‖ := by rw [map_sub, sub_add_cancel]
        _ ≤ ‖p n (v - z)‖ + ‖p n z‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_right (hp n _) _
      simpa using ge_of_tendsto hl (Eventually.of_forall hbound)
    have hclosed : IsClosed {z : Z | δ ≤ ‖v - z‖} :=
      isClosed_le continuous_const (by fun_prop)
    have hout : v ∉ S.topologicalClosure := by
      intro hin
      have h : δ ≤ ‖v - v‖ := closure_minimal hfar hclosed hin
      exact hδ.not_ge (by simpa using h)
    obtain ⟨f, hfv, hf⟩ :=
      normalized_annihilator_of_notMem S.topologicalClosure isClosed_closure v hout
    exact ⟨f, hfv, fun z hz => hf (subset_closure (show z ∈ S from hz))⟩

  let Y (k n : ℕ) := Q (((T : H → H)^[k]) (x n))
  let K (k : ℕ) := closure (Set.range (Y k))
  letI (k : ℕ) : CompactSpace ↥(K k) := isCompact_iff_compactSpace.mp (hc k)
  let d (n : ℕ) (k : ℕ) : ↥(K k) := ⟨Y k n, subset_closure ⟨n, rfl⟩⟩
  obtain ⟨l, _, φ, hφ, hl⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set ((k : ℕ) → ↥(K k)))).tendsto_subseq
      (fun n => Set.mem_univ (d n))
  let w (k : ℕ) : E := (l k).val
  have hw (k : ℕ) : Tendsto (fun n => Y k (φ n)) atTop (𝓝 (w k)) :=
    (continuous_subtype_val.tendsto (l k)).comp (((continuous_apply k).tendsto l).comp hl)
  obtain ⟨G, hGb, hG⟩ :=
    separate (fun n => g (φ n)) (Q b) (fun n => hg (φ n)) (fun n => hb (φ n))
  have hzero (k : ℕ) : G (w k) = 0 := by
    apply hG
    have hd : Tendsto (fun n => w k - Y k (φ n)) atTop (𝓝 (w k - w k)) :=
      tendsto_const_nhds.sub (hw k)
    have he : Tendsto (fun n => g (φ n) (w k - Y k (φ n))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hg (φ n) _) (by simpa using hd.norm)
    have hm' : Tendsto (fun n => g (φ n) (Y k (φ n))) atTop (𝓝 0) :=
      (hm k).comp hφ.tendsto_atTop
    simpa only [map_sub, sub_add_cancel, add_zero] using he.add hm'

  have hxbound (n : ℕ) (z : H) : ‖innerSL ℂ (x (φ n)) z‖ ≤ ‖z‖ := calc
    _ ≤ ‖x (φ n)‖ * ‖z‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (hx _) (norm_nonneg _)
    _ = _ := one_mul _
  obtain ⟨q, hqa, hq⟩ :=
    separate (fun n => innerSL ℂ (x (φ n))) a hxbound (fun n => ha (φ n))
  let R (L : H →L[ℂ] ℂ) := (InnerProductSpace.toDual ℂ H).symm L
  have repr (L : H →L[ℂ] ℂ) (v : H) : inner ℂ (R L) v = L v := by
    change ((InnerProductSpace.toDual ℂ H) ((InnerProductSpace.toDual ℂ H).symm L)) v = L v
    rw [(InnerProductSpace.toDual ℂ H).apply_symm_apply]
  have hR : R q ≠ 0 := by
    intro hz
    simpa [hz] using (repr q a).trans hqa
  let F := G.comp Q
  have hpower (k : ℕ) : ∃ A : H →L[ℂ] H, ∀ v : H, A v = ((T : H → H)^[k]) v := by
    induction k with
    | zero => exact ⟨ContinuousLinearMap.id ℂ H, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨A, hA⟩ := ih
      refine ⟨T.comp A, fun v => ?_⟩
      rw [Function.iterate_succ_apply']
      exact congrArg T (hA v)
  have hker : orbitClosure T (R q) ≤ LinearMap.ker F.toLinearMap := by
    apply orbitClosure_le_of_iterates_mem T _ _ F.isClosed_ker
    intro k
    obtain ⟨A, hA⟩ := hpower k
    let L := F.comp A
    have hy : Tendsto (fun n => G (Y k (φ n))) atTop (𝓝 (G (w k))) :=
      (G.continuous.tendsto (w k)).comp (hw k)
    rw [hzero k] at hy
    have hL : Tendsto (fun n => L (x (φ n))) atTop (𝓝 0) := by
      simpa only [L, F, ContinuousLinearMap.comp_apply, hA, Y] using hy
    have hnorm (n : ℕ) : ‖inner ℂ (x (φ n)) (R L)‖ ≤ ‖L (x (φ n))‖ :=
      le_of_eq (by rw [norm_inner_symm, repr])
    have hz : q (R L) = 0 :=
      hq _ (squeeze_zero_norm hnorm (by simpa using hL.norm))
    change F (((T : H → H)^[k]) (R q)) = 0
    rw [← hA (R q)]
    exact (repr L (R q)).symm.trans (inner_eq_zero_symm.mp ((repr q (R L)).trans hz))
  apply (exists_invariant_iff_exists_noncyclic T).mpr
  refine ⟨R q, hR, fun htop => ?_⟩
  have hin : b ∈ orbitClosure T (R q) := by rw [htop]; trivial
  exact one_ne_zero (hGb.symm.trans (hker hin))
```
