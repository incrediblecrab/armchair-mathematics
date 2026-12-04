```lean
open Filter Topology in
theorem invariant_of_iterated_orbit_pairing_decay
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x y : ℕ → H) (a b : H) (C D δ : ℝ) (hδ : 0 < δ)
    (hx : ∀ i, ‖x i‖ ≤ C) (hy : ∀ j, ‖y j‖ ≤ D)
    (ha : ∀ i, δ ≤ ‖inner ℂ (x i) a‖) (hb : ∀ j, δ ≤ ‖inner ℂ (y j) b‖)
    (hmix : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      ‖inner ℂ (y j) (((T : H → H)^[k]) (x i))‖ ≤ ε) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := by
    change (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) ≤ atTop
    first | exact Ultrafilter.of_le _ | exact?
  have rep (z : ℕ → H) (R : ℝ) (hz : ∀ n, ‖z n‖ ≤ R) :
      ∃ w : H, ∀ t : H, Tendsto (fun n => inner ℂ (z n) t) (U : Filter ℕ)
        (𝓝 (inner ℂ w t)) := by
    have bound (n : ℕ) (t : H) : ‖inner ℂ (z n) t‖ ≤ R * ‖t‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hz n) (norm_nonneg _))
    have scalar (t : H) : ∃ c : ℂ,
        Tendsto (fun n => inner ℂ (z n) t) (U : Filter ℕ) (𝓝 c) := by
      let S := Metric.closedBall (0 : ℂ) (R * ‖t‖)
      let g (n : ℕ) : S := ⟨inner ℂ (z n) t, by
        change dist (inner ℂ (z n) t) 0 ≤ R * ‖t‖
        simpa only [dist_zero_right] using bound n t⟩
      letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      letI : Nonempty S := ⟨g 0⟩
      let V : Ultrafilter S := U.map g
      have ex : ∃ s : S, (V : Filter S) ≤ 𝓝 s := by
        first
        | exact ⟨_, V.le_nhds_lim⟩
        | obtain ⟨s, _, hs⟩ :=
            (isCompact_univ : IsCompact (Set.univ : Set S)).ultrafilter_le_nhds V (by simp)
          exact ⟨s, hs⟩
        | exact?
      obtain ⟨s, hs⟩ := ex
      exact ⟨s.val, (continuous_subtype_val.tendsto s).comp
        (show Tendsto g (U : Filter ℕ) (𝓝 s) from hs)⟩
    choose l hl using scalar
    let L : H →ₗ[ℂ] ℂ :=
      { toFun := l
        map_add' := by
          intro s t
          apply tendsto_nhds_unique (hl (s + t))
          simpa only [inner_add_right] using (hl s).add (hl t)
        map_smul' := by
          intro c t
          change l (c • t) = c * l t
          apply tendsto_nhds_unique (hl (c • t))
          simpa only [inner_smul_right] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) (U : Filter ℕ) (𝓝 c)).mul (hl t) }
    let f : H →L[ℂ] ℂ := L.mkContinuous R fun t =>
      le_of_tendsto (hl t).norm (Eventually.of_forall fun n => bound n t)
    let w := (InnerProductSpace.toDual ℂ H).symm f
    have he : (InnerProductSpace.toDual ℂ H) w = f :=
      (InnerProductSpace.toDual ℂ H).apply_symm_apply _
    have hrep (t : H) : inner ℂ w t = l t :=
      congrArg (fun p : H →L[ℂ] ℂ => p t) he
    exact ⟨w, fun t => by rw [hrep]; exact hl t⟩
  obtain ⟨u, hu⟩ := rep x C hx
  obtain ⟨v, hv⟩ := rep y D hy
  have hau : δ ≤ ‖inner ℂ u a‖ := ge_of_tendsto (hu a).norm (Eventually.of_forall ha)
  have hbv : δ ≤ ‖inner ℂ v b‖ := ge_of_tendsto (hv b).norm (Eventually.of_forall hb)
  have pair (k : ℕ) (s z : H) :
      inner ℂ (((T.adjoint : H → H)^[k]) s) z = inner ℂ s (((T : H → H)^[k]) z) := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (T.adjoint : H → H), T.adjoint_inner_left,
        ih, Function.iterate_succ_apply]
  have pairNorm (k : ℕ) (s z : H) :
      ‖inner ℂ s (((T : H → H)^[k]) z)‖ = ‖inner ℂ z (((T.adjoint : H → H)^[k]) s)‖ := by
    rw [← pair, norm_inner_symm]
  have moment (k : ℕ) : inner ℂ v (((T : H → H)^[k]) u) = 0 := by
    have hlim : Tendsto (fun i => ‖inner ℂ v (((T : H → H)^[k]) (x i))‖)
        (U : Filter ℕ) (𝓝 ‖inner ℂ v (((T : H → H)^[k]) u)‖) := by
      simp only [pairNorm k]
      exact (hu _).norm
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    let ε := ‖inner ℂ v (((T : H → H)^[k]) u)‖ / 2
    have hle : ‖inner ℂ v (((T : H → H)^[k]) u)‖ ≤ ε := by
      apply le_of_tendsto hlim
      apply hU
      filter_upwards [hmix k ε (half_pos hp)] with i hi
      exact le_of_tendsto (hv _).norm (hU hi)
    dsimp only [ε] at hle
    linarith
  let f : H →L[ℂ] ℂ := innerSL ℂ v
  have hker : orbitClosure T u ≤ LinearMap.ker f.toLinearMap :=
    orbitClosure_le_of_iterates_mem T u _ f.isClosed_ker (fun k => moment k)
  apply (exists_invariant_iff_exists_noncyclic T).mpr
  refine ⟨u, fun hz => hδ.not_ge (by simpa [hz] using hau), fun htop => ?_⟩
  have hm : b ∈ orbitClosure T u := by rw [htop]; trivial
  have hz : inner ℂ v b = 0 := hker hm
  exact hδ.not_ge (by simpa only [hz, norm_zero] using hbv)
```
