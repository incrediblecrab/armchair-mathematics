```lean
noncomputable def interceptSearchSquare (b : (Fin 2 → ℚ) × ℚ) : Set (Fin 2 → ℝ) :=
  Metric.ball (fun j => (b.1 j : ℝ)) (b.2 : ℝ)

private theorem interceptSearch_rat_near {n : ℕ} (v : Fin n → ℝ)
    {d : ℝ} (hd : 0 < d) :
    ∃ a : Fin n → ℚ, dist (fun j => (a j : ℝ)) v < d := by
  classical
  have H (j : Fin n) : ∃ b : ℚ, dist (b : ℝ) (v j) < d := by
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v j - d < v j + d by linarith)
    refine ⟨b, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  choose a ha using H
  exact ⟨a, (dist_pi_lt_iff hd).2 ha⟩

private theorem interceptSearch_prod_ball {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {x x' : X} {y y' : Y} {r : ℝ}
    (hx : dist x x' < r) (hy : dist y y' < r) :
    (x, y) ∈ Metric.ball (x', y') r := by
  change max (dist x x') (dist y y') < r
  exact max_lt hx hy

set_option maxHeartbeats 0 in
private theorem interceptSearch_local_square
    (x : (Fin 2 → ℝ) × ℝ) (p : Fin 2 → ℝ)
    (G : Set (Fin 2 → ℝ)) (hG : IsOpen G) (hx : x.1 - x.2 • p ∈ G) :
    ∃ (b : (Fin 2 → ℚ) × ℚ) (s : ℝ),
      0 < s ∧ interceptSearchSquare b ⊆ G ∧
      ∀ (z : (Fin 2 → ℝ) × ℝ) (v : Fin 2 → ℝ),
        dist z x < s → dist v p < s → z.1 - z.2 • v ∈ interceptSearchSquare b := by
  let y := x.1 - x.2 • p
  obtain ⟨D, hD, hDG⟩ := Metric.isOpen_iff.mp hG y hx
  obtain ⟨r, hr₀, hr⟩ := exists_rat_btwn (show 0 < D / 2 from half_pos hD)
  obtain ⟨a, ha⟩ := interceptSearch_rat_near y hr₀
  let b : (Fin 2 → ℚ) × ℚ := (a, r)
  have hy : y ∈ interceptSearchSquare b := by
    change dist y (fun j => (a j : ℝ)) < (r : ℝ)
    rwa [dist_comm]
  have hb : interceptSearchSquare b ⊆ G := by
    intro v hv
    apply hDG
    change dist v y < D
    change dist v (fun j => (a j : ℝ)) < (r : ℝ) at hv
    exact (dist_triangle v (fun j => (a j : ℝ)) y).trans_lt
      (by linarith only [hv, ha, hr])
  let f (z : ((Fin 2 → ℝ) × ℝ) × (Fin 2 → ℝ)) := z.1.1 - z.1.2 • z.2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hopen : IsOpen (f ⁻¹' interceptSearchSquare b) :=
    (show IsOpen (interceptSearchSquare b) from Metric.isOpen_ball).preimage hf
  have hmem : (x, p) ∈ f ⁻¹' interceptSearchSquare b := hy
  obtain ⟨s, hs, hsafe⟩ := Metric.isOpen_iff.mp hopen (x, p) hmem
  refine ⟨b, s, hs, hb, ?_⟩
  intro z v hz hv
  have hpair : (z, v) ∈ Metric.ball (x, p) s := interceptSearch_prod_ball hz hv
  exact hsafe hpair

set_option maxHeartbeats 0 in
theorem rationalSquare_strict_intercept_cover
    {m : ℕ} {K : Set ((Fin 2 → ℝ) × ℝ)} (hK : IsCompact K)
    (p : Fin m → Fin 2 → ℝ) (B : Fin m → Set (Fin 2 → ℝ))
    (hm : ∀ i, MeasurableSet (B i)) (hfin : ∀ i, volume (B i) ≠ ⊤)
    (hc : ∀ z ∈ K, ∃ i, z.1 - z.2 • p i ∈ B i)
    (w : (Fin 2 → ℝ) → ℝ) (hw : Continuous w) (hw₀ : ∀ v, 0 ≤ w v)
    {L η : ℝ} (hη : 0 < η)
    (hcheap : (∑ i, w (p i) * (volume (B i)).toReal) < L) :
    ∃ (q : Fin m → Fin 2 → ℚ) (T : Fin m → Finset ((Fin 2 → ℚ) × ℚ))
        (U : Set ((Fin 2 → ℝ) × ℝ)),
      IsOpen U ∧ K ⊆ U ∧
      (∀ i, dist (fun j => (q i j : ℝ)) (p i) < η) ∧
      (∀ z ∈ U, ∃ i, z.1 - z.2 • (fun j => (q i j : ℝ)) ∈
        (⋃ b ∈ T i, interceptSearchSquare b)) ∧
      (∑ i, w (fun j => (q i j : ℝ)) *
        (volume (⋃ b ∈ T i, interceptSearchSquare b)).toReal) < L := by
  classical
  let A (i : Fin m) := (volume (B i)).toReal
  let F (z : (Fin m → Fin 2 → ℝ) × ℝ) :=
    ∑ i, w (z.1 i) * (A i + z.2)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have ho : IsOpen {z | F z < L} := isOpen_lt hF continuous_const
  have hpt : (p, (0 : ℝ)) ∈ {z | F z < L} := by simpa [F, A] using hcheap
  obtain ⟨e, he, hbudget⟩ := Metric.isOpen_iff.mp ho (p, 0) hpt
  have he' : 0 < e / 2 := half_pos he
  have hn (i : Fin m) : 0 ≤ A i + e / 2 := add_nonneg ENNReal.toReal_nonneg he'.le
  have hcap (i : Fin m) : volume (B i) < ENNReal.ofReal (A i + e / 2) := by
    apply lt_of_not_ge
    intro h
    have H := ENNReal.toReal_mono (hfin i) h
    rw [ENNReal.toReal_ofReal (hn i)] at H
    change A i + e / 2 ≤ A i at H
    linarith
  have houter (i : Fin m) : ∃ G : Set (Fin 2 → ℝ),
      B i ⊆ G ∧ IsOpen G ∧ volume G < ENNReal.ofReal (A i + e / 2) :=
    Measure.OuterRegular.outerRegular (hm i) (ENNReal.ofReal (A i + e / 2)) (hcap i)
  choose G hBG hGo hGprice using houter
  have hlocal (x : K) :
      ∃ (i : Fin m) (b : (Fin 2 → ℚ) × ℚ) (s : ℝ),
        0 < s ∧ interceptSearchSquare b ⊆ G i ∧
        ∀ (z : (Fin 2 → ℝ) × ℝ) (v : Fin 2 → ℝ),
          dist z x.val < s → dist v (p i) < s →
          z.1 - z.2 • v ∈ interceptSearchSquare b := by
    obtain ⟨i, hi⟩ := hc x.val x.property
    exact ⟨i, interceptSearch_local_square x.val (p i) (G i) (hGo i) (hBG i hi)⟩
  choose idx box rad hrad hbox hsafe using hlocal
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball x.val (rad x)) (fun _ => Metric.isOpen_ball)
    (fun z hz => Set.mem_iUnion.mpr
      ⟨⟨z, hz⟩, Metric.mem_ball_self (hrad ⟨z, hz⟩)⟩)
  let radii : Finset ℝ := insert (min η e) (t.image rad)
  have hne : radii.Nonempty := ⟨min η e, Finset.mem_insert_self _ _⟩
  let δ := radii.min' hne
  have hδ : 0 < δ := by
    have H : δ ∈ radii := radii.min'_mem hne
    rcases Finset.mem_insert.mp H with h | h
    · rw [h]
      exact lt_min hη he
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
      rw [← hx]
      exact hrad x
  have hδ₁ : δ ≤ min η e := radii.min'_le _ (Finset.mem_insert_self _ _)
  have hδ₂ (x : K) (hx : x ∈ t) : δ ≤ rad x :=
    radii.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad hx))
  choose q hq using fun i : Fin m => interceptSearch_rat_near (p i) hδ
  let v (i : Fin m) (j : Fin 2) : ℝ := q i j
  let T (i : Fin m) := (t.filter (fun x => idx x = i)).image box
  let U := ⋃ x ∈ t, Metric.ball x.val (rad x)
  let V (i : Fin m) := ⋃ b ∈ T i, interceptSearchSquare b
  have hV (i : Fin m) : V i ⊆ G i := by
    intro y hy
    obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hix : idx x = i := (Finset.mem_filter.mp hx).2
    rw [← hix]
    exact hbox x hyb
  have hprice (i : Fin m) : (volume (V i)).toReal ≤ A i + e / 2 := by
    have H := (measure_mono (hV i)).trans_lt (hGprice i)
    simpa only [ENNReal.toReal_ofReal (hn i)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top H.le
  refine ⟨q, T, U, isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball)),
    ht, fun i => (hq i).trans_le (hδ₁.trans (min_le_left _ _)), ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    refine ⟨idx x, Set.mem_iUnion₂.mpr ⟨box x, ?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
    · exact hsafe x z (v (idx x)) hzx ((hq _).trans_le (hδ₂ x hx))
  · have hv : dist v p < e :=
      (dist_pi_lt_iff he).2 fun i => (hq i).trans_le (hδ₁.trans (min_le_right _ _))
    have htime : dist (e / 2) (0 : ℝ) < e := by
      rw [Real.dist_eq, sub_zero, abs_of_pos he']
      linarith
    have H : F (v, e / 2) < L := hbudget (interceptSearch_prod_ball hv htime)
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hprice i) (hw₀ (v i))).trans_lt H
```
