```lean
open Filter Topology in
theorem invariant_of_iterated_scalar_moment_decay
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x y : ℕ → H) (a e : H) (C δ : ℝ)
    (hx : ∀ n, ‖x n‖ ≤ C) (hy : ∀ m, ‖y m‖ ≤ C) (hδ : 0 < δ)
    (hxa : ∀ n, δ ≤ ‖inner ℂ (x n) a‖)
    (hye : ∀ m, δ ≤ ‖inner ℂ (y m) e‖)
    (hmix : ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ n in atTop, ∀ᶠ m in atTop,
        ‖inner ℂ (y m) (((T : H → H)^[k]) (x n))‖ ≤ ε) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop := by
    first
    | exact ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
    | exact ⟨Ultrafilter.of _, Ultrafilter.of_le⟩
    | exact?
  have scalar (b : ℕ → ℂ) (r : ℝ) (hb : ∀ n, ‖b n‖ ≤ r) :
      ∃ c : ℂ, Tendsto b (U : Filter ℕ) (𝓝 c) := by
    let V : Ultrafilter ℂ := U.map b
    have hmem : Metric.closedBall (0 : ℂ) r ∈ (V : Filter ℂ) := by
      change ∀ᶠ n in (U : Filter ℕ), b n ∈ Metric.closedBall (0 : ℂ) r
      exact Eventually.of_forall (fun n => by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hb n)
    have hc := isCompact_closedBall (0 : ℂ) r
    have hex : ∃ c ∈ Metric.closedBall (0 : ℂ) r, (V : Filter ℂ) ≤ 𝓝 c := by
      first
      | exact (isCompact_iff_ultrafilter_le_nhds.mp hc) V hmem
      | exact (isCompact_iff_ultrafilter_le_nhds.mp hc) V (le_principal_iff.mpr hmem)
      | exact hc.ultrafilter_le_nhds V hmem
      | exact hc.ultrafilter_le_nhds hmem
      | exact?
    obtain ⟨c, _, hlim⟩ := hex
    exact ⟨c, hlim⟩
  have extract (s : ℕ → H) (hs : ∀ n, ‖s n‖ ≤ C) :
      ∃ z : H, ∀ t : H, Tendsto (fun n => ‖inner ℂ (s n) t‖)
        (U : Filter ℕ) (𝓝 ‖inner ℂ z t‖) := by
    have bound (t : H) (n : ℕ) : ‖inner ℂ (s n) t‖ ≤ C * ‖t‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hs n) (norm_nonneg _))
    choose p hp using fun t : H =>
      scalar (fun n => inner ℂ (s n) t) (C * ‖t‖) (bound t)
    let L : H →ₗ[ℂ] ℂ :=
      { toFun := p
        map_add' := by
          intro t v
          apply tendsto_nhds_unique (hp (t + v))
          simpa only [inner_add_right] using (hp t).add (hp v)
        map_smul' := by
          intro c t
          apply tendsto_nhds_unique (hp (c • t))
          simpa only [inner_smul_right, smul_eq_mul, RingHom.id_apply] using
            (tendsto_const_nhds (x := c)).mul (hp t) }
    let f := L.mkContinuous C (fun t =>
      le_of_tendsto (hp t).norm (Eventually.of_forall (bound t)))
    let z := (InnerProductSpace.toDual ℂ H).symm f
    have hrep (t : H) : inner ℂ z t = p t :=
      DFunLike.congr_fun ((InnerProductSpace.toDual ℂ H).apply_symm_apply f) t
    exact ⟨z, fun t => by rw [hrep]; exact (hp t).norm⟩
  obtain ⟨w, hw⟩ := extract x hx
  obtain ⟨v, hv⟩ := extract y hy
  have hw0 : w ≠ 0 := by
    intro heq
    have hh : δ ≤ ‖inner ℂ w a‖ := ge_of_tendsto (hw a) (Eventually.of_forall hxa)
    exact hδ.not_ge (by simpa [heq] using hh)
  have hvpin : δ ≤ ‖inner ℂ v e‖ := ge_of_tendsto (hv e) (Eventually.of_forall hye)
  have hpair (k : ℕ) (z : H) :
      inner ℂ (((T.adjoint : H → H)^[k]) v) z =
        inner ℂ v (((T : H → H)^[k]) z) := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (T.adjoint : H → H), T.adjoint_inner_left,
        ih, Function.iterate_succ_apply]
  have moment (k : ℕ) : inner ℂ v (((T : H → H)^[k]) w) = 0 := by
    let d := ((T.adjoint : H → H)^[k]) v
    have hswap (z : H) : ‖inner ℂ z d‖ = ‖inner ℂ v (((T : H → H)^[k]) z)‖ := by
      rw [norm_inner_symm, show inner ℂ d z = _ from hpair k z]
    have hout : Tendsto (fun n => ‖inner ℂ v (((T : H → H)^[k]) (x n))‖)
        (U : Filter ℕ) (𝓝 ‖inner ℂ v (((T : H → H)^[k]) w)‖) := by
      simpa only [hswap] using hw d
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    have hh : ‖inner ℂ v (((T : H → H)^[k]) w)‖ ≤
        ‖inner ℂ v (((T : H → H)^[k]) w)‖ / 2 := by
      apply le_of_tendsto hout
      filter_upwards [hU (hmix k _ (half_pos hp))] with n hn'
      exact le_of_tendsto (hv _) (hU hn')
    linarith
  let f := (InnerProductSpace.toDual ℂ H) v
  have hle : orbitClosure T w ≤ LinearMap.ker f.toLinearMap :=
    orbitClosure_le_of_iterates_mem T w _ f.isClosed_ker moment
  apply (exists_invariant_iff_exists_noncyclic T).mpr
  refine ⟨w, hw0, fun heq => ?_⟩
  rw [heq] at hle
  have hz : inner ℂ v e = 0 := hle (show e ∈ (⊤ : Submodule ℂ H) from trivial)
  exact hδ.not_ge (by simpa only [hz, norm_zero] using hvpin)
```
