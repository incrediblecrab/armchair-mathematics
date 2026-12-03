```lean
namespace ClusterGluing

open Filter Topology

theorem finite_away_geometric_clusters (C : ℕ → Set RealL2) (a : ℕ → RealL2)
    (hfin : ∀ i, (C i).Finite)
    (hrad : ∀ i, dist (a i) 0 = ((16 : ℝ) ^ i)⁻¹)
    (hsmall : ∀ i z, z ∈ C i → dist z (a i) ≤ ((16 : ℝ) ^ i)⁻¹ / 16)
    (r : ℝ) (hr : 0 < r) :
    ((({0} : Set RealL2) ∪ ⋃ i, C i) \ Metric.ball 0 r).Finite := by
  classical
  have hlim : Tendsto (fun i : ℕ => ((16 : ℝ) ^ i)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (16 : ℝ)⁻¹ by norm_num) (by norm_num))
  have he : ∀ᶠ i : ℕ in atTop, ((16 : ℝ) ^ i)⁻¹ < r / 2 :=
    hlim.eventually (gt_mem_nhds (half_pos hr))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  apply ((Finset.range N).finite_toSet.biUnion (fun i _ => hfin i)).subset
  rintro z ⟨hz, hout⟩
  rcases hz with hzero | hu
  · have hz0 : z = 0 := hzero
    subst z
    exact (hout (Metric.mem_ball_self hr)).elim
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    have hiN : i < N := by
      by_contra! h
      apply hout
      change dist z 0 < r
      have htri := dist_triangle z (a i) 0
      rw [hrad i] at htri
      linarith [hsmall i z hi, hN i h]
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hiN, hi⟩

theorem compact_of_finite_away (S : Set RealL2) (h0 : 0 ∈ S)
    (hfin : ∀ r : ℝ, 0 < r → (S \ Metric.ball 0 r).Finite) : IsCompact S := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hopen hcover
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover h0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hopen j) 0 hj
  have hrest : S \ Metric.ball 0 r ⊆ ⋃ i, U i := fun _ hz => hcover hz.1
  obtain ⟨I, hI⟩ := (hfin r hr).isCompact.elim_finite_subcover U hopen hrest
  refine ⟨insert j I, ?_⟩
  intro z hz
  by_cases hb : z ∈ Metric.ball 0 r
  · exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_insert_self _ _, hball hb⟩
  · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hI ⟨hz, hb⟩)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hzi⟩

end ClusterGluing
```
