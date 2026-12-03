```lean
open scoped ENNReal

abbrev HorizontalRatBox := (ℚ × ℚ) × (ℚ × ℚ)

def horizontalRatBox (b : HorizontalRatBox) : Set (ℝ × ℝ) :=
  Ioo (b.1.1 : ℝ) (b.2.1 : ℝ) ×ˢ Ioo (b.1.2 : ℝ) (b.2.2 : ℝ)

def horizontalRatBase (A : Finset HorizontalRatBox) : Set (ℝ × ℝ) :=
  ⋃ b ∈ A, horizontalRatBox b

private theorem horizontalRatBox_basis {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {x : ℝ × ℝ} (hx : x ∈ U) :
    ∃ b : HorizontalRatBox, x ∈ horizontalRatBox b ∧ horizontalRatBox b ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show x.1 - r < x.1 by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show x.1 < x.1 + r by linarith)
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn (show x.2 - r < x.2 by linarith)
  obtain ⟨d, hd, hd'⟩ := exists_rat_btwn (show x.2 < x.2 + r by linarith)
  refine ⟨((a,c),(b,d)), ⟨⟨ha', hb⟩, ⟨hc', hd⟩⟩, ?_⟩
  intro y hy
  have h : ((a : ℝ) < y.1 ∧ y.1 < (b : ℝ)) ∧
      ((c : ℝ) < y.2 ∧ y.2 < (d : ℝ)) := hy
  apply hball
  change max (dist y.1 x.1) (dist y.2 x.2) < r
  rw [Real.dist_eq, Real.dist_eq]
  exact max_lt (abs_lt.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩)
    (abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩)

private theorem horizontal_outward_round (D : ℕ) (hD : 0 < (D : ℝ)) (x : ℝ) :
    ∃ a : ℤ, |x| ≤ |(a : ℝ) / D| ∧ |(a : ℝ) / D - x| ≤ 1 / (D : ℝ) := by
  let k : ℤ := ⌊|x| * (D : ℝ)⌋ + 1
  have hlo : |x| * (D : ℝ) ≤ (k : ℝ) := by
    simpa [k] using (Int.lt_floor_add_one (|x| * (D : ℝ))).le
  have hhi : (k : ℝ) ≤ |x| * (D : ℝ) + 1 := by
    simpa [k] using add_le_add_right (Int.floor_le (|x| * (D : ℝ))) (1 : ℝ)
  have hl := (le_div_iff₀ hD).2 hlo
  have hn : 0 ≤ (k : ℝ) / D := (abs_nonneg x).trans hl
  have hu : (k : ℝ) / D - |x| ≤ 1 / (D : ℝ) := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hD).2
    rw [add_mul, div_mul_cancel₀ _ hD.ne']
    linarith only [hhi]
  by_cases hx : 0 ≤ x
  · refine ⟨k, by simpa only [abs_of_nonneg hn] using hl, ?_⟩
    rw [abs_of_nonneg hx] at hl hu
    rwa [abs_of_nonneg (sub_nonneg.mpr hl)]
  · refine ⟨-k, ?_, ?_⟩
    · simpa only [Int.cast_neg, neg_div, abs_neg, abs_of_nonneg hn] using hl
    · rw [abs_of_neg (lt_of_not_ge hx)] at hl hu
      rw [Int.cast_neg, neg_div, abs_of_nonpos (by linarith : -((k : ℝ) / D) - x ≤ 0)]
      linarith only [hu]

/-- Rationalize all slopes of a measurable horizontal-intercept cover of a compact
set simultaneously. The new bases are finite unions of rational open rectangles
and cover a neighborhood, with arbitrarily small excess intercept area per axis.
Rounding outward ensures that the perpendicular-area multiplier
`1 / sqrt (1 + sx^2 + sy^2)` does not increase. -/
theorem horizontal_rational_box_reduction
    {m : ℕ} {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (s : Fin m → ℝ × ℝ) (B : Fin m → Set (ℝ × ℝ))
    (hB : ∀ i, MeasurableSet (B i)) (hfin : ∀ i, volume (B i) ≠ ⊤)
    (hc : ∀ z ∈ K, ∃ i, z.1 - z.2 • s i ∈ B i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : ℕ) (p : Fin m → ℤ × ℤ) (A : Fin m → Finset HorizontalRatBox),
      0 < D ∧
      (∀ i, volume (horizontalRatBase (A i)) <
        ENNReal.ofReal ((volume (B i)).toReal + ε)) ∧
      (∀ i, let u : ℝ × ℝ := (((p i).1 : ℝ) / D, ((p i).2 : ℝ) / D)
            dist u (s i) < ε ∧ |(s i).1| ≤ |u.1| ∧ |(s i).2| ≤ |u.2|) ∧
      ∃ G : Set ((ℝ × ℝ) × ℝ), IsOpen G ∧ K ⊆ G ∧
        ∀ z ∈ G, ∃ i, z.1 - z.2 • ((((p i).1 : ℝ) / D, ((p i).2 : ℝ) / D) : ℝ × ℝ)
          ∈ horizontalRatBase (A i) := by
  classical
  have outer (i : Fin m) : ∃ U : Set (ℝ × ℝ), B i ⊆ U ∧ IsOpen U ∧
      volume U < ENNReal.ofReal ((volume (B i)).toReal + ε) := by
    have hp : 0 ≤ (volume (B i)).toReal + ε := by positivity
    have hlt : volume (B i) < ENNReal.ofReal ((volume (B i)).toReal + ε) := by
      by_contra! h
      have h' := ENNReal.toReal_mono (hfin i) h
      rw [ENNReal.toReal_ofReal hp] at h'
      linarith
    first
    | exact (B i).exists_isOpen_lt_of_lt hlt
    | exact (hB i).exists_isOpen_lt_of_lt hlt
    | exact?
  choose U hBU hU hvol using outer
  let S := Fin m → ℝ × ℝ
  let X := (ℝ × ℝ) × ℝ
  let hit (i : Fin m) (t : S × X) : ℝ × ℝ := t.2.1 - t.2.2 • t.1 i
  have hcont (i : Fin m) : Continuous (hit i) := by
    dsimp [hit, S, X]
    fun_prop
  have point (x : ↥K) :
      ∃ (i : Fin m) (b : HorizontalRatBox) (r : ℝ), 0 < r ∧
        horizontalRatBox b ⊆ U i ∧
        ∀ a : S, dist a s < r → ∀ z : X, dist z x.val < r →
          hit i (a,z) ∈ horizontalRatBox b := by
    obtain ⟨i, hi⟩ := hc x.val x.property
    obtain ⟨b, hb, hbU⟩ := horizontalRatBox_basis (hU i) (hBU i hi)
    have ho : IsOpen (horizontalRatBox b) := isOpen_Ioo.prod isOpen_Ioo
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp (ho.preimage (hcont i)) (s, x.val) hb
    refine ⟨i, b, r, hr, hbU, ?_⟩
    intro a ha z hz
    apply hball
    change max (dist a s) (dist z x.val) < r
    exact max_lt ha hz
  choose idx rect r hr hin hhit using point
  let win (x : ↥K) : Set X := Metric.ball x.val (r x)
  have cov : K ⊆ ⋃ x : ↥K, win x := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩, Metric.mem_ball_self (hr ⟨z,hz⟩)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover win (fun _ => Metric.isOpen_ball) cov
  let H := insert ε (F.image r)
  have hH : H.Nonempty := ⟨ε, Finset.mem_insert_self _ _⟩
  let ρ := H.min' hH
  have hρmem : ρ ∈ H := H.min'_mem hH
  have hρ : 0 < ρ := by
    rcases Finset.mem_insert.mp hρmem with he | hm
    · rwa [he]
    · obtain ⟨x, _, he⟩ := Finset.mem_image.mp hm
      rw [← he]
      exact hr x
  have hρε : ρ ≤ ε := Finset.min'_le H _ (Finset.mem_insert_self _ _)
  have hρr (x : ↥K) (hx : x ∈ F) : ρ ≤ r x :=
    Finset.min'_le H _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_image_of_mem r hx)))
  obtain ⟨D, hlarge⟩ := exists_nat_gt (1 / ρ)
  have hD : 0 < (D : ℝ) := (one_div_pos.mpr hρ).trans hlarge
  have hmesh : 1 / (D : ℝ) < ρ := by
    apply (div_lt_iff₀ hD).2
    simpa only [mul_comm] using (div_lt_iff₀ hρ).1 hlarge
  choose p₁ hl₁ he₁ using fun i : Fin m => horizontal_outward_round D hD (s i).1
  choose p₂ hl₂ he₂ using fun i : Fin m => horizontal_outward_round D hD (s i).2
  let σ : S := fun i => ((p₁ i : ℝ) / D, (p₂ i : ℝ) / D)
  have herr (i : Fin m) : dist (σ i) (s i) ≤ 1 / (D : ℝ) := by
    change max (dist ((p₁ i : ℝ) / D) (s i).1)
      (dist ((p₂ i : ℝ) / D) (s i).2) ≤ _
    rw [Real.dist_eq, Real.dist_eq]
    exact max_le (he₁ i) (he₂ i)
  have hσ : dist σ s < ρ :=
    (dist_pi_lt_iff hρ).2 fun i => (herr i).trans_lt hmesh
  let menu (i : Fin m) := (F.filter (fun x => idx x = i)).image rect
  have hbase (i : Fin m) : horizontalRatBase (menu i) ⊆ U i := by
    intro y hy
    obtain ⟨b, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hb, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hid : idx x = i := (Finset.mem_filter.mp hx).2
    simpa only [hid] using hin x hy
  refine ⟨D, fun i => (p₁ i, p₂ i), menu, by exact_mod_cast hD,
    fun i => (measure_mono (hbase i)).trans_lt (hvol i),
    fun i => ⟨((herr i).trans_lt hmesh).trans_le hρε, hl₁ i, hl₂ i⟩,
    ⋃ x ∈ F, win x, isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball,
    hF, ?_⟩
  intro z hz
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hxF, hz'⟩ := Set.mem_iUnion.mp hx
  refine ⟨idx x, Set.mem_iUnion.mpr ⟨rect x, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxF, rfl⟩, rfl⟩
  · exact hhit x σ (hσ.trans_le (hρr x hxF)) z hz'
```
