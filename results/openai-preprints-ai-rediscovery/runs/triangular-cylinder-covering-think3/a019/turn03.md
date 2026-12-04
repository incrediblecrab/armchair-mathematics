```lean
open scoped ENNReal

def fluxFacet (K : Set Space) (n : Space) (b : ℝ) : Set Space :=
  K ∩ {x | inner ℝ n x = b}

private theorem flux_project_shift (u x : Space) (hu : ‖u‖ = 1) (t : ℝ) :
    projection u (x + t • u) = projection u x := by
  have huu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  unfold projection
  rw [inner_add_right, real_inner_smul_right, huu, mul_one, add_smul]
  abel

private theorem flux_project_neg (u : Space) : projection (-u) = projection u := by
  funext x
  simp [projection, inner_neg_left]

private theorem flux_upper_shadow {N : ℕ} (n : Fin N → Space) (b : Fin N → ℝ)
    (K : Set Space) (hK : IsCompact K)
    (hpoly : ∀ x : Space, x ∈ K ↔ ∀ i, inner ℝ (n i) x ≤ b i)
    (u : Space) (hu : ‖u‖ = 1) :
    projection u '' K = ⋃ i, (if 0 < inner ℝ (n i) u then
      projection u '' fluxFacet K (n i) (b i) else ∅) := by
  classical
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hex : ∃ i, 0 < inner ℝ (n i) u := by
      by_contra! h
      have hcont : Continuous (fun x : Space => inner ℝ u x) := by fun_prop
      obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩ hcont.continuousOn
      have hp' : p + u ∈ K := (hpoly _).2 fun i => by
        rw [inner_add_right]
        linarith only [(hpoly p).1 hp i, h i]
      have hbad : inner ℝ u (p + u) ≤ inner ℝ u p := hmax hp'
      rw [inner_add_right, real_inner_self_eq_norm_sq, hu] at hbad
      linarith
    let S := Finset.univ.filter (fun i => 0 < inner ℝ (n i) u)
    let t (i : Fin N) := (b i - inner ℝ (n i) z) / inner ℝ (n i) u
    have hS (i : Fin N) : i ∈ S ↔ 0 < inner ℝ (n i) u := by simp [S]
    obtain ⟨i, hi⟩ := hex
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S t ⟨i, (hS i).2 hi⟩
    have hk' := (hS k).1 hk
    have ht : 0 ≤ t k := div_nonneg (sub_nonneg.mpr ((hpoly z).1 hz k)) hk'.le
    have he : t k * inner ℝ (n k) u = b k - inner ℝ (n k) z :=
      div_mul_cancel₀ _ hk'.ne'
    have hinside : z + t k • u ∈ K := (hpoly _).2 fun j => by
      rw [inner_add_right, real_inner_smul_right]
      by_cases hj : 0 < inner ℝ (n j) u
      · have hh : t k ≤ (b j - inner ℝ (n j) z) / inner ℝ (n j) u :=
          hmin j ((hS j).2 hj)
        linarith only [(le_div_iff₀ hj).1 hh]
      · linarith only [(hpoly z).1 hz j,
          mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hj)]
    apply Set.mem_iUnion.mpr
    refine ⟨k, ?_⟩
    rw [if_pos hk']
    refine ⟨z + t k • u, ⟨hinside, ?_⟩, flux_project_shift u z hu (t k)⟩
    change inner ℝ (n k) (z + t k • u) = b k
    rw [inner_add_right, real_inner_smul_right, he]
    ring
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    split_ifs at hi with hp
    · obtain ⟨z, hz, rfl⟩ := hi
      exact ⟨z, hz.1, rfl⟩
    · exact False.elim hi

private theorem flux_upper_area {N : ℕ} (n : Fin N → Space) (b : Fin N → ℝ)
    (K : Set Space) (hK : IsCompact K)
    (hpoly : ∀ x : Space, x ∈ K ↔ ∀ i, inner ℝ (n i) x ≤ b i)
    (u : Space) (hu : ‖u‖ = 1) (μ : Measure Space)
    (hseam : ∀ i j, i ≠ j → μ (projection u ''
      (fluxFacet K (n i) (b i) ∩ fluxFacet K (n j) (b j))) = 0) :
    μ (projection u '' K) = ∑ i, if 0 < inner ℝ (n i) u then
      μ (projection u '' fluxFacet K (n i) (b i)) else 0 := by
  classical
  let S (i : Fin N) : Set Space := if 0 < inner ℝ (n i) u then
    projection u '' fluxFacet K (n i) (b i) else ∅
  have hmeas (i : Fin N) : MeasurableSet (S i) := by
    dsimp only [S]
    split_ifs
    · have hc : Continuous (fun x : Space => inner ℝ (n i) x) := by fun_prop
      have hface : IsCompact (fluxFacet K (n i) (b i)) :=
        hK.inter_right (isClosed_eq hc continuous_const)
      have hproj : Continuous (projection u) := by unfold projection; fun_prop
      exact (hface.image hproj).isClosed.measurableSet
    · exact MeasurableSet.empty
  have hdis : Pairwise (fun i j => AEDisjoint μ (S i) (S j)) := by
    intro i j hij
    change μ (S i ∩ S j) = 0
    by_cases hi : 0 < inner ℝ (n i) u
    · by_cases hj : 0 < inner ℝ (n j) u
      · apply measure_mono_null ?_ (hseam i j hij)
        simp only [S, if_pos hi, if_pos hj]
        rintro q ⟨⟨x, hx, hxq⟩, ⟨y, hy, hyq⟩⟩
        let r := inner ℝ u x - inner ℝ u y
        have hxy : x = y + r • u := calc
          x = projection u x + (inner ℝ u x) • u := (sub_add_cancel _ _).symm
          _ = projection u y + (inner ℝ u x) • u :=
            congrArg (fun v => v + (inner ℝ u x) • u) (hxq.trans hyq.symm)
          _ = y + r • u := by unfold projection r; rw [sub_smul]; abel
        have he (k : Fin N) : inner ℝ (n k) x =
            inner ℝ (n k) y + r * inner ℝ (n k) u := by
          simpa only [inner_add_right, real_inner_smul_right] using
            congrArg (fun v : Space => inner ℝ (n k) v) hxy
        have hxi : inner ℝ (n i) x = b i := hx.2
        have hyj : inner ℝ (n j) y = b j := hy.2
        have hr : r = 0 := by
          rcases lt_trichotomy r 0 with h | h | h
          · linarith only [mul_neg_of_neg_of_pos h hi, he i, hxi, (hpoly y).1 hy.1 i]
          · exact h
          · linarith only [mul_pos h hj, he j, hyj, (hpoly x).1 hx.1 j]
        have hsame : x = y := by simpa only [hr, zero_smul, add_zero] using hxy
        exact ⟨x, ⟨hx, hsame.symm ▸ hy⟩, hxq⟩
      · simp [S, hj]
    · simp [S, hi]
  calc
    μ (projection u '' K) = μ (⋃ i, S i) :=
      congrArg (fun s : Set Space => μ s) (flux_upper_shadow n b K hK hpoly u hu)
    _ = ∑' i, μ (S i) := measure_iUnion₀ hdis (fun i => (hmeas i).nullMeasurableSet)
    _ = _ := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0 < inner ℝ (n i) u <;> simp [S, hi]

/-- The two endpoints of a projection fiber charge exactly two facets, up to
projected seams. This computes a polytope's shadow from individual projected
facets without assuming a brightness formula, or a triangulation of the shadow. -/
theorem facetPair_projected_facet_balance {N : ℕ}
    (n : Fin N → Space) (b : Fin N → ℝ) (K : Set Space) (hK : IsCompact K)
    (hpoly : ∀ x : Space, x ∈ K ↔ ∀ i, inner ℝ (n i) x ≤ b i)
    (u : Space) (hu : ‖u‖ = 1) (μ : Measure Space)
    (hseam : ∀ i j, i ≠ j → μ (projection u ''
      (fluxFacet K (n i) (b i) ∩ fluxFacet K (n j) (b j))) = 0) :
    μ (projection u '' K) + μ (projection u '' K) =
      ∑ i, if inner ℝ (n i) u = 0 then 0 else
        μ (projection u '' fluxFacet K (n i) (b i)) := by
  classical
  have hp := flux_upper_area n b K hK hpoly u hu μ hseam
  have hn := flux_upper_area n b K hK hpoly (-u) (by simpa using hu) μ
    (by simpa only [flux_project_neg] using hseam)
  simp only [flux_project_neg, inner_neg_right] at hn
  calc
    _ = _ := congrArg₂ (· + ·) hp hn
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases lt_trichotomy (inner ℝ (n i) u) 0 with h | h | h
      · simp [h.ne, not_lt.mpr h.le, neg_pos.mpr h]
      · simp [h]
      · simp [h.ne', h, not_lt.mpr (neg_nonpos.mpr h.le)]
```
