```lean
/-- Alteration for any number of overlay layers. A mixed triangle can be
charged to a pair it contains, so one deletion can repair many triangles.
Independent `k`-sets can also be charged rather than requiring that the
shuffle eliminate every one of them. -/
theorem many_layer_overlay_alteration
    {V ι : Type} [Fintype V] [DecidableEq V] [Nonempty ι]
    (J : SimpleGraph V) (layer : ι → SimpleGraph V) (color : V → V → ι)
    (hsym : ∀ x y, color x y = color y x)
    (hcover : ∀ {x y}, J.Adj x y → (layer (color x y)).Adj x y)
    (r k : ℕ) (hfree : ∀ i, (layer i).CliqueFree r)
    (bad : Finset (Finset V))
    (htri : ∀ {x y z}, J.Adj x y → J.Adj y z → J.Adj x z →
      color x y ≠ color y z →
        ∃ b ∈ bad, b.Nonempty ∧ b ⊆ {x, y, z})
    (hind : ∀ s : Finset V, (Jᶜ).IsNClique k s →
        ∃ b ∈ bad, b.Nonempty ∧ b ⊆ s) :
    ∃ U : Finset V, Fintype.card V ≤ U.card + bad.card ∧
      (J.induce (U : Set V)).CliqueFree r ∧
      ((J.induce (U : Set V))ᶜ).CliqueFree k := by
  classical
  let Pairs := bad.filter Finset.Nonempty
  have hne (p : ↥Pairs) : p.val.Nonempty := (Finset.mem_filter.mp p.property).2
  let pick (p : ↥Pairs) : V := (hne p).choose
  let D := Pairs.attach.image pick
  let U := (Finset.univ : Finset V) \ D
  have avoid {b : Finset V} (hb : b ∈ bad) (hn : b.Nonempty) (hu : b ⊆ U) :
      False := by
    let p : ↥Pairs := ⟨b, Finset.mem_filter.mpr ⟨hb, hn⟩⟩
    have hp : pick p ∈ b := (hne p).choose_spec
    have hd : pick p ∈ D := Finset.mem_image.mpr ⟨p, by simp, rfl⟩
    exact (Finset.mem_sdiff.mp (hu hp)).2 hd
  have hsize : Fintype.card V ≤ U.card + bad.card := by
    have hd : D.card ≤ bad.card := calc
      D.card ≤ Pairs.attach.card := Finset.card_image_le
      _ = Pairs.card := by simp
      _ ≤ bad.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hu : U.card = Fintype.card V - D.card := by
      simpa only [U, Finset.card_univ] using
        (Finset.card_sdiff_of_subset (Finset.subset_univ D))
    omega
  have monoClique (s : Finset V) (hs : s ⊆ U) (hc : J.IsClique (s : Set V)) :
      ∃ i, (layer i).IsClique (s : Set V) := by
    have turn {x y z : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
        (hxy : x ≠ y) (hyz : y ≠ z) : color x y = color y z := by
      by_cases he : x = z
      · subst z
        exact hsym x y
      · by_contra hdiff
        obtain ⟨b, hb, hn, hbt⟩ :=
          htri (hc hx hy hxy) (hc hy hz hyz) (hc hx hz he) hdiff
        apply avoid hb hn
        intro w hw
        have h : w = x ∨ w = y ∨ w = z := by simpa using hbt hw
        rcases h with h | h | h
        · simpa only [h] using hs hx
        · simpa only [h] using hs hy
        · simpa only [h] using hs hz
    by_cases hedge : ∃ a ∈ s, ∃ b ∈ s, a ≠ b
    · obtain ⟨a, ha, b, hb, hab⟩ := hedge
      refine ⟨color a b, ?_⟩
      intro x hx y hy hxy
      have heq : color a b = color x y := by
        by_cases he : b = x
        · subst x
          exact turn ha hb hy hab hxy
        · exact (turn ha hb hx hab he).trans (turn hb hx hy he hxy)
      rw [heq]
      exact hcover (hc hx hy hxy)
    · refine ⟨Classical.choice (inferInstance : Nonempty ι), ?_⟩
      intro x hx y hy hxy
      exact (hedge ⟨x, hx, y, hy, hxy⟩).elim
  have liftTile {W : Type} (F : SimpleGraph W) (H : SimpleGraph V) (f : W ↪ V)
      (hf : ∀ {x y}, F.Adj x y → H.Adj (f x) (f y))
      {n : ℕ} {t : Finset W} (ht : F.IsNClique n t) :
      H.IsNClique n (t.map f) := by
    have htc : F.IsClique (t : Set W) := by first | exact ht.isClique | exact ht.1
    have htn : t.card = n := by first | exact ht.card_eq | exact ht.2
    have hmc : H.IsClique (↑(t.map f) : Set V) := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (show x ∈ t.map f from hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (show y ∈ t.map f from hy)
      exact hf (htc ha hb (fun he => hxy (congrArg f he)))
    have hmn : (t.map f).card = n := by simpa only [Finset.card_map] using htn
    constructor <;> assumption
  let e : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let K := J.induce (U : Set V)
  have hsub (t : Finset ↥U) : t.map e ⊆ U := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact a.property
  have he : ∀ {x y : ↥U}, K.Adj x y → J.Adj (e x) (e y) := by
    intro x y h
    exact h
  have hec : ∀ {x y : ↥U}, (Kᶜ).Adj x y → (Jᶜ).Adj (e x) (e y) := by
    intro x y h
    have hxy : e x ≠ e y := fun eq => h.ne (e.injective eq)
    have hn : ¬ J.Adj (e x) (e y) := by
      change ¬ K.Adj x y
      first | exact h.2 | exact h.1
    first | exact ⟨hxy, hn⟩ | exact ⟨hn, hxy⟩
  refine ⟨U, hsize, ?_, ?_⟩
  · intro t ht
    have hh : J.IsNClique r (t.map e) := liftTile K J e he ht
    have hc : J.IsClique (↑(t.map e) : Set V) := by first | exact hh.isClique | exact hh.1
    have hn : (t.map e).card = r := by first | exact hh.card_eq | exact hh.2
    obtain ⟨i, hi⟩ := monoClique (t.map e) (hsub t) hc
    have hbad : (layer i).IsNClique r (t.map e) := by constructor <;> assumption
    first | exact hfree i (t.map e) hbad | exact hfree i hbad
  · intro t ht
    obtain ⟨b, hb, hn, hbt⟩ := hind (t.map e) (liftTile (Kᶜ) (Jᶜ) e hec ht)
    exact avoid hb hn (fun _ hw => hsub t (hbt hw))
```
