```lean
/-- Put a separately chosen label on every point in each direction. If every
independent set of the line gadget `H` fits in one of `U`'s templates, the
displayed count suffices to hit every `k`-set with an edge. `good` can restrict
the labelings, for example to those meeting an edge budget. -/
theorem line_template_overlay_selection
    {I B V C T : Type*} [Fintype I] [Fintype B] [Fintype V] [Fintype C] [Fintype T]
    (line : I → V → B) (H : SimpleGraph C) (U : T → Finset C) (A k : ℕ)
    (hA : ∀ t, (U t).card ≤ A)
    (hcover : ∀ s : Finset C, (∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y) →
      ∃ t, s ⊆ U t)
    (good : Finset (I → V → C))
    (hsmall : (Fintype.card T ^ Fintype.card B) ^ Fintype.card I *
        (Fintype.card V).choose k *
        (A ^ k * Fintype.card C ^ (Fintype.card V - k)) ^ Fintype.card I <
      good.card) :
    ∃ f ∈ good, ∀ s : Finset V, s.card = k →
      ∃ (i : I) (x y : V), x ∈ s ∧ y ∈ s ∧ line i x = line i y ∧
        H.Adj (f i x) (f i y) := by
  classical
  let Q := (Finset.univ : Finset V).powersetCard k
  let mass := A ^ k * Fintype.card C ^ (Fintype.card V - k)
  let cell (u : I → B → T) (s : Finset V) (i : I) (x : V) : Finset C :=
    if x ∈ s then U (u i (line i x)) else Finset.univ
  let box (u : I → B → T) (s : Finset V) : Finset (I → V → C) :=
    Fintype.piFinset fun i => Fintype.piFinset (cell u s i)
  let bad : Finset (I → V → C) :=
    Finset.univ.biUnion fun u => Q.biUnion (box u)
  have hone (u : I → B → T) (s : Finset V) (hs : s.card = k) (i : I) :
      (Fintype.piFinset (cell u s i)).card ≤ mass := by
    let d (x : V) := if x ∈ s then A else Fintype.card C
    have hu : s ∪ (Finset.univ \ s) = Finset.univ := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    have hd : Disjoint s (Finset.univ \ s) :=
      Finset.disjoint_left.mpr fun _ hx hx' => (Finset.mem_sdiff.mp hx').2 hx
    calc
      _ = ∏ x : V, (cell u s i x).card := by simp [Fintype.card_piFinset]
      _ ≤ ∏ x : V, d x := by
        apply Finset.prod_le_prod'
        intro x _
        by_cases hx : x ∈ s
        · simpa [d, cell, hx] using hA (u i (line i x))
        · simp [d, cell, hx]
      _ = ∏ x ∈ s ∪ (Finset.univ \ s), d x := by rw [hu]
      _ = (∏ x ∈ s, d x) * ∏ x ∈ Finset.univ \ s, d x := Finset.prod_union hd
      _ = (∏ _x ∈ s, A) * ∏ _x ∈ Finset.univ \ s, Fintype.card C := by
        apply congrArg₂ (· * ·)
        · exact Finset.prod_congr rfl fun x hx => if_pos hx
        · exact Finset.prod_congr rfl fun x hx => if_neg (Finset.mem_sdiff.mp hx).2
      _ = mass := by
        simp [mass, Finset.card_sdiff_of_subset (Finset.subset_univ s), hs]
  have hbox (u : I → B → T) (s : Finset V) (hs : s.card = k) :
      (box u s).card ≤ mass ^ Fintype.card I := by
    calc
      _ = ∏ i : I, (Fintype.piFinset (cell u s i)).card := by
        simp only [box, Fintype.card_piFinset]
      _ ≤ ∏ _i : I, mass := Finset.prod_le_prod' fun i _ => hone u s hs i
      _ = _ := by simp
  have hdir (u : I → B → T) :
      (Q.biUnion (box u)).card ≤ (Fintype.card V).choose k * mass ^ Fintype.card I := by
    calc
      _ ≤ ∑ s ∈ Q, (box u s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Q, mass ^ Fintype.card I :=
        Finset.sum_le_sum fun s hs => hbox u s (Finset.mem_powersetCard.mp hs).2
      _ = _ := by simp [Q, nsmul_eq_mul]
  have hlt : bad.card < good.card := calc
    bad.card ≤ ∑ u : I → B → T, (Q.biUnion (box u)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u : I → B → T, (Fintype.card V).choose k * mass ^ Fintype.card I :=
      Finset.sum_le_sum fun u _ => hdir u
    _ = (Fintype.card T ^ Fintype.card B) ^ Fintype.card I *
        (Fintype.card V).choose k * mass ^ Fintype.card I := by
      simp [Fintype.card_fun, nsmul_eq_mul, Nat.mul_assoc]
    _ < _ := hsmall
  have hex : ∃ f ∈ good, f ∉ bad := by
    by_contra! h
    exact (Nat.not_le_of_lt hlt) (Finset.card_le_card fun f hf => h f hf)
  obtain ⟨f, hfg, hf⟩ := hex
  refine ⟨f, hfg, ?_⟩
  intro s hs
  by_contra hn
  let L (i : I) (b : B) := (s.filter fun x => line i x = b).image (f i)
  have hL (i : I) (b : B) : ∃ t, L i b ⊆ U t := by
    apply hcover
    intro a ha c hc e
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hxs, hxb⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys, hyb⟩ := Finset.mem_filter.mp hy
    exact hn ⟨i, x, y, hxs, hys, hxb.trans hyb.symm, e⟩
  choose u hu using hL
  apply hf
  refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨s, ?_, ?_⟩⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    apply Fintype.mem_piFinset.mpr
    intro x
    by_cases hx : x ∈ s
    · simp only [cell, if_pos hx]
      exact hu i (line i x) (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)
    · simp [cell, hx]
```
