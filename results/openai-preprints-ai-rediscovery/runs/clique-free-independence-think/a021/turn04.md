```lean
private theorem overlay_wedge_local {X : Type*} (R B : SimpleGraph X)
    (hr : ∀ x y z, R.Adj x y → B.Adj x z → ¬ B.Adj y z)
    (hb : ∀ x y z, B.Adj x y → R.Adj x z → ¬ R.Adj y z)
    {s : Set X} (hs : (R ⊔ B).IsClique s) :
    R.IsClique s ∨ B.IsClique s := by
  classical
  by_cases h : B.IsClique s
  · exact Or.inr h
  left
  change ¬ (∀ ⦃x : X⦄, x ∈ s → ∀ ⦃y : X⦄, y ∈ s → x ≠ y → B.Adj x y) at h
  push_neg at h
  obtain ⟨x, hx, y, hy, hxy, hmiss⟩ := h
  have red : R.Adj x y :=
    (show R.Adj x y ∨ B.Adj x y from hs hx hy hxy).resolve_right hmiss
  have star (z : X) (hz : z ∈ s) (hxz : x ≠ z) : R.Adj x z := by
    by_cases he : z = y
    · simpa only [he] using red
    apply (show R.Adj x z ∨ B.Adj x z from hs hx hz hxz).resolve_right
    intro blue
    rcases (show R.Adj y z ∨ B.Adj y z from hs hy hz (Ne.symm he)) with ryz | byz
    · exact hb x z y blue red ryz.symm
    · exact hr x y z red blue byz
  intro a ha b hbs hab
  by_cases hax : a = x
  · subst a
    exact star b hbs hab
  by_cases hbx : b = x
  · subst b
    exact (star a ha hab.symm).symm
  exact (show R.Adj a b ∨ B.Adj a b from hs ha hbs hab).resolve_right
    (fun blue => hb a b x blue
      (star a ha (Ne.symm hax)).symm (star b hbs (Ne.symm hbx)).symm)

private theorem overlay_push_clique {X V : Type*} (G : SimpleGraph V)
    (e : X ↪ V) (s : Finset X) (hs : (G.comap e).IsClique (s : Set X)) :
    G.IsClique (↑(s.map e) : Set V) := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (show x ∈ s.map e from hx)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (show y ∈ s.map e from hy)
  exact hs ha hb (fun hab => hxy (congrArg e hab))

open Classical in
private theorem overlay_pull_degree {X V : Type*} [Fintype X] [Fintype V]
    (G : SimpleGraph V) (e : X ↪ V) (x : X) :
    (G.comap e).degree x ≤ G.degree (e x) := by
  have hi : ((G.comap e).neighborFinset x).map e ⊆ G.neighborFinset (e x) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    simpa only [SimpleGraph.mem_neighborFinset] using hz
  simpa using Finset.card_le_card hi

open Classical in
theorem overlay_graph_certificate {X V W : Type*} [Fintype X] [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : X ↪ V) (f : X ↪ W)
    (r k : ℕ) (hG : G.CliqueFree r) (hH : H.CliqueFree r)
    (hred : ∀ x y z : X, G.Adj (e x) (e y) →
      H.Adj (f x) (f z) → ¬ H.Adj (f y) (f z))
    (hblue : ∀ x y z : X, H.Adj (f x) (f y) →
      G.Adj (e x) (e z) → ¬ G.Adj (e y) (e z))
    (hind : ∀ s : Finset X, s.card = k →
      ¬ (Gᶜ.IsClique (↑(s.map e) : Set V) ∧ Hᶜ.IsClique (↑(s.map f) : Set W))) :
    let F := G.comap e ⊔ H.comap f
    F.CliqueFree r ∧ Fᶜ.CliqueFree k ∧
      ∀ x : X, F.degree x ≤ G.degree (e x) + H.degree (f x) := by
  let R := G.comap e
  let B := H.comap f
  change (R ⊔ B).CliqueFree r ∧ (R ⊔ B)ᶜ.CliqueFree k ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases overlay_wedge_local R B hred hblue hs.isClique with h | h
    · exact hG (s.map e) ⟨overlay_push_clique G e s h, by simpa using hs.card_eq⟩
    · exact hH (s.map f) ⟨overlay_push_clique H f s h, by simpa using hs.card_eq⟩
  · intro s hs
    apply hind s hs.card_eq
    constructor
    · apply overlay_push_clique Gᶜ e s
      intro x hx y hy hxy
      have ha := hs.isClique hx hy hxy
      exact ⟨fun he => hxy (e.injective he), fun he => ha.2 (Or.inl he)⟩
    · apply overlay_push_clique Hᶜ f s
      intro x hx y hy hxy
      have ha := hs.isClique hx hy hxy
      exact ⟨fun he => hxy (f.injective he), fun he => ha.2 (Or.inr he)⟩
  · intro x
    have hu : (R ⊔ B).neighborFinset x = R.neighborFinset x ∪ B.neighborFinset x := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, Finset.mem_union]
    have hcard (T : SimpleGraph X) [Fintype (T.neighborSet x)] :
        (T.neighborFinset x).card = T.degree x := by simp
    calc
      (R ⊔ B).degree x = ((R ⊔ B).neighborFinset x).card := (hcard (R ⊔ B)).symm
      _ = (R.neighborFinset x ∪ B.neighborFinset x).card := congrArg Finset.card hu
      _ ≤ (R.neighborFinset x).card + (B.neighborFinset x).card := Finset.card_union_le _ _
      _ ≤ G.degree (e x) + H.degree (f x) := by
        simpa [R, B] using Nat.add_le_add (overlay_pull_degree G e x) (overlay_pull_degree H f x)
```
