```lean
private theorem bandEnvelope {X J : Type*} [PseudoMetricSpace X]
    (T : Finset J) (v : J → X → ℝ)
    (hv : ∀ i ∈ T, ∀ x y, v i x ≤ v i y + dist x y) :
    ∃ g : X → ℝ,
      (∀ x y, g x ≤ g y + dist x y) ∧
      (∀ x, 0 ≤ g x) ∧
      (∀ i ∈ T, ∀ x, v i x ≤ g x) ∧
      ∀ x z, 0 ≤ z → (∀ i ∈ T, v i x ≤ z) → g x ≤ z := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => 0, by simpa using (fun x y : X => dist_nonneg (x := x) (y := y)),
        fun _ => le_rfl, by simp, fun _ _ hz _ => hz⟩
  | insert i T hi ih =>
      obtain ⟨g, hg, hpos, hdom, hleast⟩ := ih
        (fun j hj => hv j (Finset.mem_insert_of_mem hj))
      refine ⟨fun x => max (v i x) (g x), ?_, ?_, ?_, ?_⟩
      · intro x y
        apply max_le
        · exact (hv i (Finset.mem_insert_self ..) x y).trans
            (add_le_add_right (le_max_left ..) _)
        · exact (hg x y).trans (add_le_add_right (le_max_right ..) _)
      · intro x
        exact (hpos x).trans (le_max_right ..)
      · intro j hj x
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact le_max_left .. 
        · exact (hdom j hj x).trans (le_max_right ..)
      · intro x z hz H
        exact max_le (H i (Finset.mem_insert_self ..))
          (hleast x z hz fun j hj => H j (Finset.mem_insert_of_mem hj))

/-- The positive entries of a pointwise sparse family of Lipschitz functions can
be selected by a fixed number of globally Lipschitz functions. Ties need no
consistent ordering. -/
private theorem bandRankSelectors {X I : Type*} [PseudoMetricSpace X]
    [Fintype X] [Fintype I] (m : ℕ) (h : I → X → ℝ)
    (hlip : ∀ i x y, h i x ≤ h i y + dist x y)
    (hdepth : ∀ x, (Finset.univ.filter (fun i => 0 < h i x)).card ≤ m) :
    ∃ g : Fin m → X → ℝ, (∀ n x y, g n x ≤ g n y + dist x y) ∧
      ∀ i x, 0 < h i x → ∃ n, g n x = h i x := by
  classical
  let B (i : I) (x : X) := Finset.univ.filter (fun j => h i x < h j x)
  have notmem (i : I) (x : X) : i ∉ B i x := by simp [B]
  have compare (i j : I) (x y : X) (he : (B i x).card = (B j y).card) :
      h i x ≤ h j y + dist x y := by
    by_contra! H
    have sub : insert i (B i x) ⊆ B j y := by
      intro t ht
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · linarith [hlip i x y]
      · have ht' : h i x < h t x := (Finset.mem_filter.mp ht).2
        linarith [hlip t x y]
    have hc := Finset.card_le_card sub
    simp only [Finset.card_insert_of_notMem (notmem i x)] at hc
    omega
  let T (n : Fin m) :=
    (Finset.univ : Finset (X × I)).filter (fun p => (B p.2 p.1).card = n.val)
  let v (p : X × I) (x : X) := h p.2 p.1 - dist x p.1
  have vLip (p : X × I) (x y : X) : v p x ≤ v p y + dist x y := by
    dsimp [v]
    have H := dist_triangle y x p.1
    rw [dist_comm y x] at H
    linarith
  choose g hg _hgpos hdom hleast using
    fun n : Fin m => bandEnvelope (T n) v (fun p _ => vLip p)
  refine ⟨g, hg, ?_⟩
  intro i x hx
  have sub : insert i (B i x) ⊆ Finset.univ.filter (fun j => 0 < h j x) := by
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hx
    · exact hx.trans (Finset.mem_filter.mp hj).2
  have hc := (Finset.card_le_card sub).trans (hdepth x)
  simp only [Finset.card_insert_of_notMem (notmem i x)] at hc
  let n : Fin m := ⟨(B i x).card, by omega⟩
  refine ⟨n, le_antisymm (hleast n x _ hx.le ?_) ?_⟩
  · intro p hp
    have he : (B p.2 p.1).card = (B i x).card := (Finset.mem_filter.mp hp).2
    have H := compare p.2 i p.1 x he
    rw [dist_comm p.1 x] at H
    dsimp [v]
    linarith
  · have hp : (x, i) ∈ T n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    simpa [v] using hdom n (x, i) hp x

/-- Single-scale charts need only bounded *local multiplicity* of the scales
where they are requested. `A i` marks the first endpoints of requests at scale
`s i`; the other endpoint need not be marked. No charts on different scales
are required to agree. With `k` coordinates per scale the output uses
`m * (k + 1)` coordinates, independently of the number of scales. -/
theorem sparse_bad_band_chart {X I K : Type*} [PseudoMetricSpace X]
    [Fintype X] [Fintype I] (m : ℕ) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hsep : ∀ i j, i ≠ j → 2 * s i ≤ s j ∨ 2 * s j ≤ s i)
    (A : I → Finset X)
    (hdepth : ∀ x, (Finset.univ.filter
      (fun i => ∃ a ∈ A i, dist x a < s i)).card ≤ m)
    (u : I → K → X → ℝ)
    (ur : ∀ i l x, 0 ≤ u i l x ∧ u i l x ≤ s i / 8)
    (ulip : ∀ i l x y, u i l x ≤ u i l y + dist x y) :
    ∃ F : Fin m ⊕ (Fin m × K) → X → ℝ,
      (∀ c x y, |F c x - F c y| ≤ dist x y) ∧
      ∀ i x, x ∈ A i → ∀ y l, ∃ c,
        |u i l x - u i l y| ≤ |F c x - F c y| := by
  classical
  let v (i : I) (a x : X) := s i - dist x a
  have vlip (i : I) (a x y : X) : v i a x ≤ v i a y + dist x y := by
    dsimp [v]
    have H := dist_triangle y x a
    rw [dist_comm y x] at H
    linarith
  choose h hlip _hpos hdom hleast using
    fun i => bandEnvelope (A i) (v i) (fun a _ => vlip i a)
  have hmark (i : I) (x : X) (hx : x ∈ A i) : h i x = s i := by
    apply le_antisymm
    · exact hleast i x _ (hs i).le (fun a _ => sub_le_self _ dist_nonneg)
    · simpa [v] using hdom i x hx x
  have depth (x : X) : (Finset.univ.filter (fun i => 0 < h i x)).card ≤ m := by
    apply le_trans (Finset.card_le_card ?_) (hdepth x)
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra! H
    have hz : h i x ≤ 0 := hleast i x 0 le_rfl (fun a ha => sub_nonpos.mpr (H a ha))
    exact (not_lt_of_ge hz) (Finset.mem_filter.mp hi).2
  obtain ⟨g, hg, pick⟩ := bandRankSelectors m h hlip depth
  let w (p : Fin m × K) (i : I) (x : X) :=
    min (u i p.2 x) (s i / 4 - |g p.1 x - s i|)
  have wlip (p : Fin m × K) (i : I) (x y : X) :
      w p i x ≤ w p i y + dist x y := by
    have H := hg p.1 y x
    rw [dist_comm y x] at H
    have ht : |g p.1 y - s i| ≤ |g p.1 x - s i| + dist x y := by
      apply abs_le.mpr
      constructor
      · linarith [hg p.1 x y, neg_abs_le (g p.1 x - s i)]
      · linarith [le_abs_self (g p.1 x - s i)]
    dsimp [w]
    by_cases hy : u i p.2 y ≤ s i / 4 - |g p.1 y - s i|
    · rw [min_eq_left hy]
      exact (min_le_left ..).trans (ulip i p.2 x y)
    · rw [min_eq_right (le_of_not_ge hy)]
      exact (min_le_right ..).trans (by linarith)
  choose G hG _hGpos Gdom Gleast using
    fun p : Fin m × K => bandEnvelope Finset.univ (w p) (fun i _ => wlip p i)
  have recover (n : Fin m) (l : K) (i : I) (z : X)
      (hz : |g n z - s i| ≤ s i / 8) : G (n, l) z = u i l z := by
    have self : w (n, l) i z = u i l z := by
      apply min_eq_left
      linarith [(ur i l z).2]
    apply le_antisymm
    · apply Gleast (n, l) z _ (ur i l z).1
      intro j _
      by_cases he : j = i
      · simpa [he, self]
      · have hh : s j / 4 ≤ |g n z - s j| := by
          rcases hsep j i he with H | H
          · linarith [(abs_le.mp hz).1, le_abs_self (g n z - s j)]
          · linarith [(abs_le.mp hz).2, neg_abs_le (g n z - s j)]
        exact (min_le_right ..).trans (by linarith [(ur i l z).1])
    · simpa only [self] using Gdom (n, l) i (Finset.mem_univ _) z
  let F : Fin m ⊕ (Fin m × K) → X → ℝ := Sum.elim g G
  have FL (c) (x y : X) : F c x ≤ F c y + dist x y := by
    cases c with
    | inl n => exact hg n x y
    | inr p => exact hG p x y
  refine ⟨F, ?_, ?_⟩
  · intro c x y
    have H := FL c y x
    rw [dist_comm y x] at H
    exact abs_le.mpr ⟨by linarith, by linarith [FL c x y]⟩
  · intro i x hx y l
    obtain ⟨n, hn⟩ := pick i x (by rw [hmark i x hx]; exact hs i)
    rw [hmark i x hx] at hn
    by_cases hy : |g n y - s i| ≤ s i / 8
    · refine ⟨Sum.inr (n, l), ?_⟩
      change _ ≤ |G (n, l) x - G (n, l) y|
      have hx' : |g n x - s i| ≤ s i / 8 := by rw [hn, sub_self, abs_zero]; positivity
      rw [recover n l i x hx', recover n l i y hy]
    · refine ⟨Sum.inl n, ?_⟩
      change _ ≤ |g n x - g n y|
      rw [hn, abs_sub_comm (s i) (g n y)]
      apply le_trans _ (le_of_not_ge hy)
      exact abs_le.mpr ⟨by linarith [(ur i l x).1, (ur i l y).2],
        by linarith [(ur i l x).2, (ur i l y).1]⟩
```
