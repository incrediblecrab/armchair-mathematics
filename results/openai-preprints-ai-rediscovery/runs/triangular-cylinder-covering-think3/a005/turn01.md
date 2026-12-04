```lean
open scoped ENNReal

theorem compact_chart_cover_by_robust_rational_squares
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {m : ℕ} (F : Fin m → X → ℝ × ℝ) (hF : ∀ i, Continuous (F i))
    (B : Fin m → Set (ℝ × ℝ)) (L : Fin m → ℝ≥0∞)
    (hL : ∀ i, volume (B i) < L i)
    (hc : ∀ x ∈ K, ∃ i, F i x ∈ B i) :
    let square := fun q : (ℚ × ℚ) × ℚ =>
      Metric.ball ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ)
    ∃ (S : Fin m → Finset ((ℚ × ℚ) × ℚ)) (δ : ℝ), 0 < δ ∧
      (∀ i, volume (⋃ q ∈ S i, square q) < L i) ∧
      ∀ x ∈ K, ∃ i, ∃ q ∈ S i, Metric.ball (F i x) δ ⊆ square q := by
  classical
  intro square
  have outer (i : Fin m) :
      ∃ U : Set (ℝ × ℝ), B i ⊆ U ∧ IsOpen U ∧ volume U < L i := by
    have hh := hL i
    first
    | exact (B i).exists_isOpen_lt_of_lt hh
    | exact (B i).exists_isOpen_lt_of_lt volume hh
    | obtain ⟨U, h₁, h₂, h₃⟩ := (B i).exists_isOpen_lt_of_lt hh
      exact ⟨U, by assumption, by assumption, by assumption⟩
    | obtain ⟨U, h₁, h₂, h₃⟩ := (B i).exists_isOpen_lt_of_lt volume hh
      exact ⟨U, by assumption, by assumption, by assumption⟩
    | exact?
  choose U hBU hU hUL using outer
  have fit (i : Fin m) (y : ℝ × ℝ) (hy : y ∈ U i) :
      ∃ q : (ℚ × ℚ) × ℚ, 0 < (q.2 : ℝ) ∧
        dist y ((q.1.1 : ℝ), (q.1.2 : ℝ)) < (q.2 : ℝ) / 2 ∧
        square q ⊆ U i := by
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp (hU i) y hy
    obtain ⟨r, hr, hrd⟩ := exists_rat_btwn (show (0 : ℝ) < d / 2 by positivity)
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn
      (show y.1 < y.1 + (r : ℝ) / 2 by linarith)
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn
      (show y.2 < y.2 + (r : ℝ) / 2 by linarith)
    let o : ℝ × ℝ := ((a : ℝ), (b : ℝ))
    have hyo : dist y o < (r : ℝ) / 2 := by
      change max (dist y.1 (a : ℝ)) (dist y.2 (b : ℝ)) < _
      simp only [max_lt_iff, Real.dist_eq, abs_lt]
      constructor <;> constructor <;> linarith
    refine ⟨((a,b),r), hr, hyo, ?_⟩
    intro z hz
    apply hball
    change dist z y < d
    change dist z o < (r : ℝ) at hz
    calc
      dist z y ≤ dist z o + dist o y := dist_triangle _ _ _
      _ < d := by rw [dist_comm o y]; linarith
  let J := {p : Fin m × ((ℚ × ℚ) × ℚ) //
    0 < (p.2.2 : ℝ) ∧ square p.2 ⊆ U p.1}
  let V (j : J) : Set X := F j.val.1 ⁻¹'
    Metric.ball ((j.val.2.1.1 : ℝ), (j.val.2.1.2 : ℝ)) ((j.val.2.2 : ℝ) / 2)
  have hVo (j : J) : IsOpen (V j) := Metric.isOpen_ball.preimage (hF _)
  have hKV : K ⊆ ⋃ j : J, V j := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    obtain ⟨q, hr, hm, hs⟩ := fit i _ (hBU i hi)
    exact Set.mem_iUnion.mpr ⟨⟨(i,q), hr, hs⟩, hm⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo hKV
  let S (i : Fin m) : Finset ((ℚ × ℚ) × ℚ) :=
    (s.filter fun j => j.val.1 = i).image fun j => j.val.2
  have hSU (i : Fin m) : (⋃ q ∈ S i, square q) ⊆ U i := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨q, hq, hy⟩ := hy
    change q ∈ (s.filter fun j : J => j.val.1 = i).image (fun j => j.val.2) at hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have he : j.val.1 = i := (Finset.mem_filter.mp hj).2
    simpa only [he] using j.property.2 hy
  have margin (t : Finset J) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ t, δ ≤ (j.val.2.2 : ℝ) / 2 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert j t hj ih =>
      obtain ⟨d, hd, ht⟩ := ih
      refine ⟨min d ((j.val.2.2 : ℝ) / 2), lt_min hd (half_pos j.property.1), ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (ht p hp)
  obtain ⟨δ, hδ, hδs⟩ := margin s
  refine ⟨S, δ, hδ, fun i => (measure_mono (hSU i)).trans_lt (hUL i), ?_⟩
  intro x hx
  have hx' := hs hx
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨j, hj, hv⟩ := hx'
  have hmem : j.val.2 ∈ S j.val.1 :=
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩
  refine ⟨j.val.1, j.val.2, hmem, ?_⟩
  let o : ℝ × ℝ := ((j.val.2.1.1 : ℝ), (j.val.2.1.2 : ℝ))
  change dist (F j.val.1 x) o < (j.val.2.2 : ℝ) / 2 at hv
  intro y hy
  change dist y (F j.val.1 x) < δ at hy
  change dist y o < (j.val.2.2 : ℝ)
  calc
    dist y o ≤ dist y (F j.val.1 x) + dist (F j.val.1 x) o := dist_triangle _ _ _
    _ < _ := by linarith [hδs j hj]
```
