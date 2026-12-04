```lean
open scoped Pointwise

private theorem searchHull_convex_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K U : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hU : IsOpen U) (hin : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : Set E, Convex ℝ C ∧ C ⊆ U ∧
      ∀ x ∈ K, Metric.ball x r ⊆ C := by
  classical
  have localBall (x : K) :
      ∃ d : ℝ, 0 < d ∧ Metric.ball x.val (d + d) ⊆ U := by
    obtain ⟨s, hs, hsafe⟩ := Metric.isOpen_iff.mp hU x.val (hin x.property)
    refine ⟨s / 2, half_pos hs, ?_⟩
    simpa only [show s / 2 + s / 2 = s by ring] using hsafe
  choose d hd hsafe using localBall
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball x.val (d x)) (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr
      ⟨⟨x, hx⟩, Metric.mem_ball_self (hd ⟨x, hx⟩)⟩)
  let R : Finset ℝ := insert 1 (t.image d)
  have hne : R.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let r := R.min' hne
  have hr : 0 < r := by
    have hm : r ∈ R := R.min'_mem hne
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      norm_num
    · obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h
      rw [← heq]
      exact hd x
  have hmin (x : K) (hx : x ∈ t) : r ≤ d x :=
    R.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d hx))
  refine ⟨r, hr, K + Metric.ball (0 : E) r,
    hconv.add (convex_ball _ _), ?_, ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (ht hx)
    apply hsafe a
    change dist (x + y) a.val < d a + d a
    have hxy : dist (x + y) x < r := by
      rw [dist_eq_norm, show x + y - x = y by abel]
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    exact (dist_triangle _ x _).trans_lt
      (add_lt_add (hxy.trans_le (hmin a ha)) hxa)
  · intro x hx y hy
    refine ⟨x, hx, y - x, ?_, by abel⟩
    simpa only [Metric.mem_ball, dist_zero_right, dist_eq_norm] using hy

private theorem searchHull_box_mem {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : Convex ℝ C) (l u : Fin n → ℝ) (hlu : ∀ i, l i < u i)
    (hcorn : ∀ v : Fin n → ℝ, (∀ i, v i = l i ∨ v i = u i) → v ∈ C)
    (y : Fin n → ℝ) (hy : ∀ i, l i ≤ y i ∧ y i ≤ u i) : y ∈ C := by
  classical
  have H (s : Finset (Fin n)) :
      ∀ v : Fin n → ℝ, (∀ j, l j ≤ v j ∧ v j ≤ u j) →
        (∀ j, j ∉ s → v j = l j ∨ v j = u j) → v ∈ C := by
    induction s using Finset.induction_on with
    | empty =>
      intro v _ hh
      exact hcorn v (fun j => hh j (by simp))
    | @insert i s _ ih =>
      intro v hv hh
      let g (a : ℝ) (j : Fin n) := if j = i then a else v j
      have hend (a : ℝ) (ha : a = l i ∨ a = u i) : g a ∈ C := by
        apply ih
        · intro j
          by_cases hj : j = i
          · subst j
            have h : l i ≤ a ∧ a ≤ u i := by
              rcases ha with rfl | rfl
              · exact ⟨le_rfl, (hlu i).le⟩
              · exact ⟨(hlu i).le, le_rfl⟩
            simpa [g] using h
          · simpa [g, hj] using hv j
        · intro j hj
          by_cases he : j = i
          · subst j
            simpa [g] using ha
          · simpa [g, he] using hh j (by simp [he, hj])
      let a := (v i - l i) / (u i - l i)
      have hd : 0 < u i - l i := sub_pos.mpr (hlu i)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (hv i).1) hd.le
      have ha' : a ≤ 1 := (div_le_one hd).mpr (by linarith only [(hv i).2])
      have he : a * (u i - l i) = v i - l i := div_mul_cancel₀ _ hd.ne'
      have hm := hC (hend (l i) (Or.inl rfl)) (hend (u i) (Or.inr rfl))
        (sub_nonneg.mpr ha') ha (show 1 - a + a = 1 by ring)
      have heq : (1 - a) • g (l i) + a • g (u i) = v := by
        funext j
        change (1 - a) * g (l i) j + a * g (u i) j = v j
        by_cases hj : j = i
        · subst j
          simp only [g, if_pos rfl]
          linear_combination he
        · simp only [g, if_neg hj]
          ring
      rwa [heq] at hm
  exact H Finset.univ y hy (by simp)

set_option maxHeartbeats 0 in
theorem rationalHull_outer_buffer {n : ℕ} {K U : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hU : IsOpen U) (hin : K ⊆ U) :
    ∃ V : Finset (Fin n → ℚ),
      let H := convexHull ℝ ((fun q : Fin n → ℚ => fun j => (q j : ℝ)) ''
        (V : Set (Fin n → ℚ)))
      K ⊆ interior H ∧ H ⊆ U := by
  classical
  obtain ⟨r, hr, C, hC, hCU, hball⟩ := searchHull_convex_collar hK hconv hU hin
  choose l hl₁ hl₂ using fun (x : K) (j : Fin n) =>
    exists_rat_btwn (show x.val j - r < x.val j by linarith)
  choose u hu₁ hu₂ using fun (x : K) (j : Fin n) =>
    exists_rat_btwn (show x.val j < x.val j + r by linarith)
  let O (x : K) : Set (Fin n → ℝ) :=
    ⋂ j : Fin n, (fun v : Fin n → ℝ => v j) ⁻¹' Set.Ioo (l x j : ℝ) (u x j : ℝ)
  have hopen (x : K) : IsOpen (O x) :=
    isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)
  have hself (x : K) : x.val ∈ O x :=
    Set.mem_iInter.mpr fun j => ⟨hl₂ x j, hu₁ x j⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hopen
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hself ⟨x, hx⟩⟩)
  let corner (x : K) (b : Fin n → Bool) : Fin n → ℚ :=
    fun j => if b j = true then u x j else l x j
  let V : Finset (Fin n → ℚ) := t.biUnion fun x => Finset.univ.image (corner x)
  let ev (q : Fin n → ℚ) (j : Fin n) : ℝ := q j
  let H := convexHull ℝ (ev '' (V : Set (Fin n → ℚ)))
  refine ⟨V, ?_⟩
  change K ⊆ interior H ∧ H ⊆ U
  constructor
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht hz)
    have hsub : O x ⊆ H := by
      intro y hy
      apply searchHull_box_mem (convex_convexHull ℝ _)
        (fun j => (l x j : ℝ)) (fun j => (u x j : ℝ))
        (fun j => (hl₂ x j).trans (hu₁ x j)) _ y
      · intro v hv
        let b (j : Fin n) := decide (v j = (u x j : ℝ))
        have he : ev (corner x b) = v := by
          funext j
          by_cases h : v j = (u x j : ℝ)
          · simp [ev, corner, b, h]
          · simpa [ev, corner, b, h] using ((hv j).resolve_right h).symm
        apply subset_convexHull ℝ _
        exact ⟨corner x b, Finset.mem_biUnion.mpr
          ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩, he⟩
      · intro j
        have hj : (l x j : ℝ) < y j ∧ y j < (u x j : ℝ) := Set.mem_iInter.mp hy j
        exact ⟨hj.1.le, hj.2.le⟩
    exact interior_maximal hsub (hopen x) hzx
  · refine (convexHull_min (t := C) ?_ hC).trans hCU
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    apply hball x.val x.property
    apply (dist_pi_lt_iff hr).2
    intro j
    rw [Real.dist_eq, abs_lt]
    by_cases h : b j = true
    · simp only [ev, corner, if_pos h]
      constructor <;> linarith only [hu₁ x j, hu₂ x j, hr]
    · simp only [ev, corner, if_neg h]
      constructor <;> linarith only [hl₁ x j, hl₂ x j, hr]

theorem rationalHull_outer_in_chart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (e : (Fin n → ℝ) ≃L[ℝ] E) {K U : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hU : IsOpen U) (hin : K ⊆ U) :
    ∃ V : Finset (Fin n → ℚ),
      let H := convexHull ℝ ((fun q : Fin n → ℚ => fun j => (q j : ℝ)) ''
        (V : Set (Fin n → ℚ)))
      K ⊆ e '' interior H ∧ e '' H ⊆ U := by
  let K' := e.symm '' K
  have hc : Convex ℝ K' := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨a • x + b • y, hconv hx hy ha hb hab, by simp⟩
  have hi : K' ⊆ e ⁻¹' U := by
    rintro _ ⟨x, hx, rfl⟩
    change e (e.symm x) ∈ U
    simpa using hin hx
  obtain ⟨V, h₁, h₂⟩ := rationalHull_outer_buffer
    (hK.image e.symm.continuous) hc (hU.preimage e.continuous) hi
  refine ⟨V, ?_, ?_⟩
  · intro x hx
    exact ⟨e.symm x, h₁ ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact h₂ hy
```
