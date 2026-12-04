```lean
theorem compact_cover_stable_cores
    {K : Set Space} (hK : IsCompact K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (hopen : ∀ i, IsOpen (c i).carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ S : Fin m → Set Space,
      (∀ i, IsCompact (S i) ∧ S i ⊆ K) ∧ K ⊆ ⋃ i, S i ∧
      ∀ i (v : Space), ‖v‖ = 1 → dist v (c i).axis < δ →
        projection v '' S i ⊆ projection v '' (c i).base := by
  classical
  have hcov : K ⊆ ⋃ i, (c i).carrier :=
    fun x hx => Set.mem_iUnion.mpr (hc x hx)
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric hK hopen hcov
  let S (i : Fin m) : Set Space :=
    K ∩ ⋂ y : {y : Space // y ∉ (c i).carrier}, {x : Space | ε ≤ dist x y.val}
  have hcompact (i : Fin m) : IsCompact (S i) := by
    apply hK.inter_right
    apply isClosed_iInter
    intro y
    exact isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hcover : K ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i, hi⟩ := hball x hx
    refine Set.mem_iUnion.mpr ⟨i, hx, Set.mem_iInter.mpr fun y => ?_⟩
    change ε ≤ dist x y.val
    by_contra! h
    exact y.property (hi (Metric.mem_ball.mpr (by simpa only [dist_comm] using h)))
  have hsafe (i : Fin m) {x y : Space} (hx : x ∈ S i) (hy : dist y x < ε) :
      y ∈ (c i).carrier := by
    by_contra hn
    have H : ε ≤ dist x y := Set.mem_iInter.mp hx.2 ⟨y, hn⟩
    rw [dist_comm] at H
    exact (not_lt_of_ge H) hy
  obtain ⟨r, hr⟩ : ∃ r : ℝ, K ⊆ Metric.ball (0 : Space) r := by
    first
    | exact hK.isBounded.subset_ball 0
    | exact (Metric.isBounded_iff_subset_ball (0 : Space)).mp hK.isBounded
  let R : ℝ := |r| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hnorm {x : Space} (hx : x ∈ K) : ‖x‖ ≤ R := by
    have H : ‖x‖ < r := by simpa using Metric.mem_ball.mp (hr hx)
    dsimp [R]
    linarith [le_abs_self r]
  refine ⟨min (1/2) (ε/(2*R)), lt_min (by norm_num) (by positivity), S,
    fun i => ⟨hcompact i, fun _ hx => hx.1⟩, hcover, ?_⟩
  intro i v hv hnear
  let u := (c i).axis
  have hu : ‖u‖ = 1 := (c i).unit_axis
  have huu : inner ℝ u u = 1 := by simp [real_inner_self_eq_norm_sq, hu]
  have hnear' : dist v u < min (1/2) (ε/(2*R)) := hnear
  have hd₁ : ‖v-u‖ < 1/2 := by
    simpa only [dist_eq_norm] using (lt_min_iff.mp hnear').1
  have hd₂ : ‖u-v‖ < ε/(2*R) := by
    rw [← dist_eq_norm, dist_comm]
    exact (lt_min_iff.mp hnear').2
  have hinner : |inner ℝ u v - 1| ≤ ‖v-u‖ := by
    simpa only [inner_sub_right, huu, hu, one_mul] using
      (abs_real_inner_le_norm u (v-u))
  have hhalf : 1/2 ≤ inner ℝ u v := by
    linarith only [(abs_le.mp hinner).1, hd₁]
  have hpos : 0 < inner ℝ u v := by linarith
  rintro _ ⟨x, hx, rfl⟩
  let t := inner ℝ u x / inner ℝ u v
  let b := x - t • v
  have ht : |t| ≤ 2*R := by
    have H : |inner ℝ u x| ≤ R := by
      exact (by simpa only [hu, one_mul] using abs_real_inner_le_norm u x :
        |inner ℝ u x| ≤ ‖x‖).trans (hnorm hx.1)
    dsimp [t]
    rw [abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [H, mul_nonneg hR.le (sub_nonneg.mpr hhalf)]
  have hbperp : inner ℝ u b = 0 := by
    dsimp only [b, t]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hpos.ne', sub_self]
  have hmove : dist (b + t • u) x < ε := by
    have he : b + t • u - x = t • (u-v) := by
      dsimp only [b]
      rw [smul_sub]
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖u-v‖ ≤ (2*R) * ‖u-v‖ :=
        mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ < ε := by
        linarith only [(lt_div_iff₀ (by positivity : 0 < 2*R)).mp hd₂]
  have hb : b ∈ (c i).base := by
    have H := hsafe i hx hmove
    rw [quarterGrid_carrier_eq_preimage] at H
    change projection u (b + t • u) ∈ (c i).base at H
    simpa [projection, inner_add_right, real_inner_smul_right, huu, hbperp] using H
  refine ⟨b, hb, ?_⟩
  change projection v (x - t • v) = projection v x
  simp only [projection, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hv, one_pow, mul_one, sub_smul]
  abel
```
