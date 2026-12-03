```lean
open Filter Topology

-- Each polynomial in the compressed operator gives a lower bound on the
-- extension cost, independent of which invariant Schur cut is chosen.
theorem cut_extension_cost_certificate
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (F : Submodule ℂ H) (h x v : H) (δ : ℝ)
    (hpin : ∀ w ∈ F, δ ≤ dist h w) (hB : ∀ w ∈ F, B w ∈ F) (hv : v ∈ F) :
    δ - dist h (B x) ≤ ‖B‖ * dist x v := by
  have ht := (hpin _ (hB _ hv)).trans (dist_triangle h (B x) (B v))
  have hb : dist (B x) (B v) ≤ ‖B‖ * dist x v := by
    simpa only [dist_eq_norm, map_sub] using B.le_opNorm (x - v)
  linarith

-- K can be the unit sphere of an old Krylov prefix. If every seed in K
-- can hit the open pin ball by a polynomial, no arbitrarily late cut
-- excluding that ball can approximate even a moving seed from K.
theorem compact_seed_extension_barrier
    {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : ℕ → ι → H →L[ℂ] H) (B : ι → H →L[ℂ] H)
    (F : ℕ → Submodule ℂ H) (K : Set H) (hK : IsCompact K) (h : H) (δ : ℝ)
    (hconv : ∀ p x, Tendsto (fun j => A j p x) atTop (𝓝 (B p x)))
    (hbound : ∀ p, ∃ C : ℝ, ∀ j v, ‖A j p v‖ ≤ C * ‖v‖)
    (hinv : ∀ j p v, v ∈ F j → A j p v ∈ F j)
    (hpin : ∀ j v, v ∈ F j → δ ≤ dist h v)
    (hhit : ∀ x ∈ K, ∃ p, dist h (B p x) < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ K, ∀ v ∈ F j, η ≤ dist x v := by
  classical
  by_contra! hbad
  have bad (n : ℕ) := hbad ((1 / 2 : ℝ) ^ n) (by positivity) n
  choose j hj x hx v hv hd using bad
  have hjlim : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  obtain ⟨a, ha, φ, hφ, hxa⟩ := hK.tendsto_subseq hx
  obtain ⟨p, hp⟩ := hhit a ha
  obtain ⟨C, hC⟩ := hbound p
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdiff : Tendsto (fun n => v n - x n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun n => norm_nonneg _) _ hpow
    intro n
    simpa only [dist_comm (x n) (v n), dist_eq_norm] using (hd n).le
  have hva : Tendsto (fun i => v (φ i)) atTop (𝓝 a) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      (hdiff.comp hφ.tendsto_atTop).add hxa
  have herr : Tendsto (fun i => A (j (φ i)) p (v (φ i) - a)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun i => norm_nonneg _) (fun i => hC _ _)
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hva).const_mul C
  have htraj : Tendsto (fun i => A (j (φ i)) p (v (φ i))) atTop (𝓝 (B p a)) := by
    simpa only [Function.comp_apply, map_sub, sub_add_cancel, zero_add] using
      herr.add ((hconv p a).comp (hjlim.comp hφ.tendsto_atTop))
  have hclosed : IsClosed {w : H | δ ≤ dist h w} :=
    isClosed_le continuous_const (continuous_const.dist continuous_id)
  exact hp.not_ge (hclosed.mem_of_tendsto htraj
    (Eventually.of_forall fun i => hpin _ _ (hinv _ p _ (hv (φ i)))))
```
