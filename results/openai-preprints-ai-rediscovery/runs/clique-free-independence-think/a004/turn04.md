```lean
section
open Classical
open scoped BigOperators

/-- Count stars in the link remaining after an independent `k`-set is occupied.
If the star has `j > k` leaves, its leaves and the occupied set give an
independent `(k+j)`-set `J`. All possible centers for the same `J` form
one independent set: any two centers hit more than half of `J`, so share
a neighbor in the link. Knowing the center recovers the occupied set. -/
theorem exposed_star_layer_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hf : G.CliqueFree 4) (x : V) (A : Finset V)
    (hA : ∀ v ∈ A, G.Adj x v) (a k j : ℕ) (hkj : k < j)
    (hcap : ∀ B ⊆ A, (∀ v ∈ B, ∀ w ∈ B, ¬ G.Adj v w) → B.card ≤ a) :
    let stable : Finset V → Prop := fun B => ∀ v ∈ B, ∀ w ∈ B, ¬ G.Adj v w
    let layer := fun t => (A.powersetCard t).filter stable
    let free := fun K : Finset V => A.filter (fun v => v ∉ K ∧ ∀ w ∈ K, ¬ G.Adj v w)
    (∑ K ∈ layer k, ∑ u ∈ free K, ((free K).filter (G.Adj u)).card.choose j) ≤
      (layer (k+j)).card * a := by
  classical
  intro stable layer free
  have neAdj {v w : V} (h : G.Adj v w) : v ≠ w := by
    rintro rfl
    simp at h
  have tri {u v w : V} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
      (huv : G.Adj u v) (huw : G.Adj u w) : ¬ G.Adj v w := by
    intro hvw
    have hxu := hA u hu
    have hxv := hA v hv
    have hxw := hA w hw
    apply hf ({x, u, v, w} : Finset V)
    constructor
    · intro b hb c hc hbc
      change b ∈ ({x,u,v,w} : Finset V) at hb
      change c ∈ ({x,u,v,w} : Finset V) at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb hc
      rcases hb with h | h | h | h <;> subst b <;>
        rcases hc with h | h | h | h <;> subst c <;>
        first | exact (hbc rfl).elim | assumption | exact SimpleGraph.Adj.symm (by assumption)
    · simp [neAdj hxu, neAdj hxv, neAdj hxw, neAdj huv, neAdj huw, neAdj hvw]
  let hit := fun (J : Finset V) (u : V) => J.filter (G.Adj u)
  let centers := fun J : Finset V => A.filter (fun u => (hit J u).card = j)
  have hcBound {J : Finset V} (hJ : J ∈ layer (k+j)) : (centers J).card ≤ a := by
    obtain ⟨hJA, hsize⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1
    apply hcap _ (fun _ hv => (Finset.mem_filter.mp hv).1)
    intro u hu v hv huv
    obtain ⟨huA, huc⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvA, hvc⟩ := Finset.mem_filter.mp hv
    have hd : Disjoint (hit J u) (hit J v) := by
      apply Finset.disjoint_left.mpr
      intro w hwu hwv
      obtain ⟨hwJ, huw⟩ := Finset.mem_filter.mp hwu
      exact tri huA hvA (hJA hwJ) huv huw (Finset.mem_filter.mp hwv).2
    have hsub : hit J u ∪ hit J v ⊆ J := by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h <;> exact (Finset.mem_filter.mp h).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, huc, hvc, hsize] at hc
    omega
  let src : Finset (Σ _ : Finset V, Σ _ : V, Finset V) :=
    (layer k).sigma (fun K => (free K).sigma
      (fun u => ((free K).filter (G.Adj u)).powersetCard j))
  let dst : Finset (Σ _ : Finset V, V) := (layer (k+j)).sigma centers
  let enc : (Σ _ : Finset V, Σ _ : V, Finset V) → (Σ _ : Finset V, V) :=
    fun p => ⟨p.1 ∪ p.2.2, p.2.1⟩
  let dec : (Σ _ : Finset V, V) → (Σ _ : Finset V, Σ _ : V, Finset V) :=
    fun q => ⟨q.1 \ hit q.1 q.2, ⟨q.2, hit q.1 q.2⟩⟩
  have spec (p) (hp : p ∈ src) : enc p ∈ dst ∧ dec (enc p) = p := by
    rcases p with ⟨K, u, S⟩
    obtain ⟨hK, hrest⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hu, hS⟩ := Finset.mem_sigma.mp hrest
    obtain ⟨hkA, hkstab⟩ := Finset.mem_filter.mp hK
    obtain ⟨hKA, hKsize⟩ := Finset.mem_powersetCard.mp hkA
    obtain ⟨huf, _, huK⟩ := Finset.mem_filter.mp hu
    obtain ⟨hsub, hSsize⟩ := Finset.mem_powersetCard.mp hS
    have hs {v : V} (hv : v ∈ S) :
        (v ∈ A ∧ v ∉ K ∧ ∀ w ∈ K, ¬ G.Adj v w) ∧ G.Adj u v := by
      obtain ⟨h, e⟩ := Finset.mem_filter.mp (hsub hv)
      exact ⟨Finset.mem_filter.mp h, e⟩
    have hd : Disjoint K S :=
      Finset.disjoint_left.mpr (fun _ hk h => (hs h).1.2.1 hk)
    have hhit : hit (K ∪ S) u = S := by
      ext v
      constructor
      · intro hv
        obtain ⟨h, huv⟩ := Finset.mem_filter.mp hv
        exact (Finset.mem_union.mp h).elim (fun hk => (huK v hk huv).elim) id
      · intro hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hv, (hs hv).2⟩
    have hdiff : (K ∪ S) \ S = K := by
      ext v
      constructor
      · intro hv
        obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hv
        exact (Finset.mem_union.mp hm).resolve_right hn
      · intro hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hv, fun h => (hs h).1.2.1 hv⟩
    constructor
    · apply Finset.mem_sigma.mpr
      constructor
      · apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_powersetCard.mpr
          refine ⟨?_, by rw [Finset.card_union_of_disjoint hd, hKsize, hSsize]⟩
          intro v hv
          exact (Finset.mem_union.mp hv).elim (fun hk => hKA hk) (fun h => (hs h).1.1)
        · intro v hv w hw
          rcases Finset.mem_union.mp hv with hv | hv <;>
            rcases Finset.mem_union.mp hw with hw | hw
          · exact hkstab v hv w hw
          · exact fun h => (hs hw).1.2.2 v hv h.symm
          · exact (hs hv).1.2.2 w hw
          · exact tri huf (hs hv).1.1 (hs hw).1.1 (hs hv).2 (hs hw).2
      · change u ∈ centers (K ∪ S)
        exact Finset.mem_filter.mpr ⟨huf, (congrArg Finset.card hhit).trans hSsize⟩
    · change (⟨(K ∪ S) \ hit (K ∪ S) u, ⟨u, hit (K ∪ S) u⟩⟩ :
          Σ _ : Finset V, Σ _ : V, Finset V) = ⟨K, ⟨u, S⟩⟩
      rw [hhit, hdiff]
  have hi : (src.image enc).card = src.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    exact ((spec p hp).2).symm.trans ((congrArg dec he).trans (spec q hq).2)
  have hc : src.card ≤ dst.card := by
    rw [← hi]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (spec p hp).1
  calc
    _ = src.card := by simp only [src, Finset.card_sigma, Finset.card_powersetCard]
    _ ≤ dst.card := hc
    _ = ∑ J ∈ layer (k+j), (centers J).card := by simp only [dst, Finset.card_sigma]
    _ ≤ ∑ _J ∈ layer (k+j), a := Finset.sum_le_sum (fun _ h => hcBound h)
    _ = _ := by simp

end
```
