```lean
namespace BookFlag

def Indep {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

noncomputable def faces {V : Type} (G : SimpleGraph V) (S : Finset V) :
    Finset (Finset V) := by
  classical
  exact S.powerset.filter (Indep G)

noncomputable def available {V : Type} (G : SimpleGraph V) (T S : Finset V) :
    Finset V := by
  classical
  exact S.filter (fun x => ∀ y ∈ T, ¬ G.Adj x y)

theorem restrict_iff {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (T S J : Finset V) (hT : Indep G T) :
    J ⊆ S ∧ Indep G (T ∪ J) ↔ J ∈ faces G (available G T S) := by
  classical
  simp only [faces, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hJS, hI⟩
    constructor
    · intro x hx
      exact Finset.mem_filter.mpr ⟨hJS hx, fun y hy =>
        hI x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy)⟩
    · intro x hx y hy
      exact hI x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
  · rintro ⟨hJA, hJ⟩
    have ha : ∀ x ∈ J, x ∈ S ∧ ∀ y ∈ T, ¬ G.Adj x y :=
      fun x hx => Finset.mem_filter.mp (hJA hx)
    refine ⟨fun x hx => (ha x hx).1, ?_⟩
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hT x hx y hy
    · exact fun h => (ha y hy).2 x hx h.symm
    · exact (ha x hx).2 y hy
    · exact hJ x hx y hy

theorem available_union {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (T C E : Finset V) :
    available G T (C ∪ E) = available G T C ∪ available G T E := by
  classical
  exact Finset.filter_union ..

theorem faces_eq {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C E : Finset V) (hC : Indep G C)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → G.Adj u v)
    (hCE : ∀ x ∈ C, ∀ u ∈ E, G.Adj x u) :
    faces G (C ∪ E) = C.powerset ∪ E.image (fun u => ({u} : Finset V)) := by
  classical
  ext J
  simp only [faces, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨hsub, hInd⟩
    by_cases h : ∃ u ∈ E, u ∈ J
    · obtain ⟨u, hu, huJ⟩ := h
      refine Or.inr ⟨u, hu, Finset.Subset.antisymm ?_ ?_⟩
      · simpa only [Finset.singleton_subset_iff] using huJ
      · intro x hx
        have hxu : x = u := by
          by_contra hn
          rcases Finset.mem_union.mp (hsub hx) with hxC | hxE
          · exact hInd x hx u huJ (hCE x hxC u hu)
          · exact hInd x hx u huJ (hE x hxE u hu hn)
        exact Finset.mem_singleton.mpr hxu
    · exact Or.inl (fun x hx =>
        (Finset.mem_union.mp (hsub hx)).resolve_right (fun he => h ⟨x, he, hx⟩))
  · rintro (hJC | ⟨u, hu, rfl⟩)
    · exact ⟨fun x hx => Finset.mem_union_left _ (hJC hx),
        fun x hx y hy => hC x (hJC hx) y (hJC hy)⟩
    · constructor
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hu)
      · intro x hx y hy
        obtain rfl := Finset.mem_singleton.mp hx
        obtain rfl := Finset.mem_singleton.mp hy
        simp

theorem partition_count {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C E : Finset V) (hC : Indep G C)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → G.Adj u v)
    (hCE : ∀ x ∈ C, ∀ u ∈ E, G.Adj x u) :
    (faces G (C ∪ E)).card = 2 ^ C.card + E.card := by
  classical
  have hd : Disjoint C.powerset (E.image (fun u => ({u} : Finset V))) := by
    refine Finset.disjoint_left.mpr ?_
    intro J hJC hJE
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hJE
    have huC := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hJC)
    simpa using hCE u huC u hu
  rw [faces_eq G C E hC hE hCE, Finset.card_union_of_disjoint hd,
    Finset.card_powerset, Finset.card_image_of_injective]
  intro u v huv
  simpa using huv

theorem marked_count {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C E : Finset V) (hC : Indep G C)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → G.Adj u v)
    (hCE : ∀ x ∈ C, ∀ u ∈ E, G.Adj x u) {x : V} (hx : x ∈ C) :
    ((faces G (C ∪ E)).filter (fun J => x ∈ J)).card = 2^(C.card - 1) := by
  classical
  have hxE : x ∉ E := by
    intro he
    simpa using hCE x hx x he
  have hf : (faces G (C ∪ E)).filter (fun J => x ∈ J) =
      (C.erase x).powerset.image (fun J => insert x J) := by
    rw [faces_eq G C E hC hE hCE]
    ext J
    constructor
    · intro h
      obtain ⟨hmem, hxJ⟩ := Finset.mem_filter.mp h
      have hJC : J ⊆ C := by
        rcases Finset.mem_union.mp hmem with hp | he
        · exact Finset.mem_powerset.mp hp
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
          exact (hxE ((Finset.mem_singleton.mp hxJ).symm ▸ hu)).elim
      refine Finset.mem_image.mpr ⟨J.erase x, Finset.mem_powerset.mpr ?_,
        Finset.insert_erase hxJ⟩
      intro y hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hJC (Finset.mem_erase.mp hy).2⟩
    · intro h
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_powerset.mpr ?_),
        Finset.mem_insert_self _ _⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hK hy)).2
  rw [hf, Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_erase_of_mem hx]
  intro A hA B hB hab
  have hnA : x ∉ A := fun ha => (Finset.mem_erase.mp (Finset.mem_powerset.mp hA ha)).1 rfl
  have hnB : x ∉ B := fun hb => (Finset.mem_erase.mp (Finset.mem_powerset.mp hB hb)).1 rfl
  simpa [hnA, hnB] using congrArg (fun J : Finset V => J.erase x) hab

theorem endpoint_count {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C E : Finset V) (hC : Indep G C)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → G.Adj u v)
    (hCE : ∀ x ∈ C, ∀ u ∈ E, G.Adj x u) {u : V} (hu : u ∈ E) :
    ((faces G (C ∪ E)).filter (fun J => u ∈ J)).card = 1 := by
  classical
  have hn : u ∉ C := fun hc => (G.loopless.irrefl u) (hCE u hc u hu)
  have heq : (faces G (C ∪ E)).filter (fun J => u ∈ J) = {{u}} := by
    rw [faces_eq G C E hC hE hCE]
    ext J
    constructor
    · intro h
      obtain ⟨hj, huj⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_union.mp hj with hp | hi
      · exact (hn (Finset.mem_powerset.mp hp huj)).elim
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
        obtain rfl := Finset.mem_singleton.mp huj
        simp
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨u, hu, rfl⟩), Finset.mem_singleton_self u⟩
  simp [heq]

end BookFlag
```
