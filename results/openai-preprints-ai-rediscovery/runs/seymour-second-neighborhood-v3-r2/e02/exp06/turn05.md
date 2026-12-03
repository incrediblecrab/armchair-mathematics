```lean
namespace ModuleErasure

variable {V : Type} {r : V → V → Prop}

def Uniform (r : V → V → Prop) (M : Finset V) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ z ∉ M, (r x z ↔ r y z) ∧ (r z x ↔ r z y)

def eraseInside (r : V → V → Prop) (M : Finset V) (x y : V) : Prop :=
  r x y ∧ ¬ (x ∈ M ∧ y ∈ M)

def restrictTo (r : V → V → Prop) (M : Finset V) (x y : M) : Prop :=
  r x.val y.val

def Bad [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card

noncomputable def arcs [Fintype V] (r : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e => r e.1 e.2)

private theorem memFirst [Fintype V] {t : V → V → Prop} {x y : V} :
    y ∈ firstNeighbors t x ↔ t x y := by classical simp [firstNeighbors]

private theorem splitCard [DecidableEq V] (A M : Finset V) :
    (A \ M).card + (A ∩ M).card = A.card := by
  have hd : Disjoint (A \ M) (A ∩ M) := Finset.disjoint_left.mpr
    (fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp k).2)
  have he : (A \ M) ∪ (A ∩ M) = A := by
    ext z
    by_cases hz : z ∈ M <;> simp [hz]
  rw [← Finset.card_union_of_disjoint hd, he]

theorem restrict_counts [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (M : Finset V) (a : M) :
    (firstNeighbors (restrictTo r M) a).card = (firstNeighbors r a.val ∩ M).card ∧
    (secondNeighbors (restrictTo r M) a).card ≤ (secondNeighbors r a.val ∩ M).card := by
  classical
  let e : M ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hf : (firstNeighbors (restrictTo r M) a).map e = firstNeighbors r a.val ∩ M := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      have hay : restrictTo r M a y := (memFirst (t := restrictTo r M)).mp hy
      exact Finset.mem_inter.mpr ⟨(memFirst (t := r)).mpr hay, y.property⟩
    · intro hz
      obtain ⟨hy, hm⟩ := Finset.mem_inter.mp hz
      have haz : r a.val z := (memFirst (t := r)).mp hy
      exact Finset.mem_map.mpr ⟨⟨z, hm⟩,
        (memFirst (t := restrictTo r M) (x := a) (y := ⟨z, hm⟩)).mpr haz, rfl⟩
  have hs : (secondNeighbors (restrictTo r M) a).map e ⊆ secondNeighbors r a.val ∩ M := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hne, hn, u, hau, huy⟩ :=
      (template_mem_secondNeighbors (restrictTo r M) a y).mp hy
    exact Finset.mem_inter.mpr ⟨(template_mem_secondNeighbors r a.val y.val).mpr
      ⟨fun h => hne (Subtype.ext h), hn, u.val, hau, huy⟩, y.property⟩
  constructor
  · rw [← hf, Finset.card_map]
  · simpa only [Finset.card_map] using Finset.card_le_card hs

theorem erase_bad [Fintype V] [DecidableEq V] {M : Finset V}
    (hr : IsOriented r) (hm : Uniform r M) (bad : Bad r) {a : V} (ha : a ∈ M)
    (goodInside : (firstNeighbors r a ∩ M).card ≤ (secondNeighbors r a ∩ M).card) :
    Bad (eraseInside r M) := by
  have haBad := bad a
  have cs := splitCard (secondNeighbors r a) M
  have cf := splitCard (firstNeighbors r a) M
  have extBad : (secondNeighbors r a \ M).card < (firstNeighbors r a \ M).card := by omega
  intro x
  by_cases hx : x ∈ M
  · have hf : firstNeighbors (eraseInside r M) x = firstNeighbors r a \ M := by
      ext z
      rw [memFirst, Finset.mem_sdiff, memFirst]
      constructor
      · rintro ⟨hxz, h⟩
        have hz : z ∉ M := fun hz => h ⟨hx, hz⟩
        exact ⟨(hm x hx a ha z hz).1.mp hxz, hz⟩
      · rintro ⟨haz, hz⟩
        exact ⟨(hm x hx a ha z hz).1.mpr haz, fun h => hz h.2⟩
    have hs : secondNeighbors (eraseInside r M) x ⊆ secondNeighbors r a \ M := by
      intro z hz
      obtain ⟨_, hn, u, hxu, huz⟩ :=
        (template_mem_secondNeighbors (eraseInside r M) x z).mp hz
      have hu : u ∉ M := fun hu => hxu.2 ⟨hx, hu⟩
      have hau := (hm x hx a ha u hu).1.mp hxu.1
      have hzm : z ∉ M := by
        intro hzm
        exact hr.asymmetric ((hm x hx z hzm u hu).1.mp hxu.1) huz.1
      have hza : z ≠ a := fun e => hzm (e ▸ ha)
      have hnaz : ¬ r a z := fun h =>
        hn ⟨(hm x hx a ha z hzm).1.mpr h, fun h' => hzm h'.2⟩
      exact Finset.mem_sdiff.mpr ⟨(template_mem_secondNeighbors r a z).mpr
        ⟨hza, hnaz, u, hau, huz.1⟩, hzm⟩
    rw [hf]
    exact lt_of_le_of_lt (Finset.card_le_card hs) extBad
  · have hf : firstNeighbors (eraseInside r M) x = firstNeighbors r x := by
      ext z
      simp only [memFirst, eraseInside, hx, false_and, not_false_eq_true, and_true]
    have hs : secondNeighbors (eraseInside r M) x ⊆ secondNeighbors r x := by
      intro z hz
      obtain ⟨hne, hn, u, hxu, huz⟩ :=
        (template_mem_secondNeighbors (eraseInside r M) x z).mp hz
      exact (template_mem_secondNeighbors r x z).mpr
        ⟨hne, fun h => hn ⟨h, fun h' => hx h'.1⟩, u, hxu.1, huz.1⟩
    rw [hf]
    exact lt_of_le_of_lt (Finset.card_le_card hs) (bad x)

theorem minimal_module_independent [Fintype V]
    (hr : IsOriented r) (bad : Bad r)
    (minOrder : ∀ (T : Type) [Fintype T] [Nonempty T] (t : T → T → Prop),
      Fintype.card T < Fintype.card V → IsOriented t → ¬ Bad t)
    (minArcs : ∀ t : V → V → Prop,
      (arcs t).card < (arcs r).card → IsOriented t → ¬ Bad t)
    {M : Finset V} (hm : Uniform r M) (proper : ∃ z, z ∉ M) :
    ∀ x ∈ M, ∀ y ∈ M, ¬ r x y := by
  classical
  intro x hx y hy hxy
  have : Nonempty (↥M) := ⟨⟨x, hx⟩⟩
  have ltM : Fintype.card (↥M) < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    obtain ⟨z, hz⟩ := proper
    intro all
    obtain ⟨a, rfl⟩ := all z
    exact hz a.property
  have hro : IsOriented (restrictTo r M) :=
    ⟨fun a => hr.loopless a.val, fun {_ _} h => hr.asymmetric h⟩
  have hnb := minOrder (↥M) (restrictTo r M) ltM hro
  unfold Bad at hnb
  push Not at hnb
  obtain ⟨a, hag⟩ := hnb
  obtain ⟨hf, hs⟩ := restrict_counts r M a
  have hbad := erase_bad hr hm bad a.property (hf ▸ hag.trans hs)
  have heo : IsOriented (eraseInside r M) :=
    ⟨fun z h => hr.loopless z h.1, fun {_ _} h k => hr.asymmetric h.1 k.1⟩
  apply minArcs (eraseInside r M) _ heo hbad
  apply Finset.card_lt_card
  have memArc (t : V → V → Prop) (e : V × V) : e ∈ arcs t ↔ t e.1 e.2 := by simp [arcs]
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun e he => (memArc r e).mpr (((memArc _ e).mp he).1), ?_⟩
  intro eq
  have hin : (x,y) ∈ arcs r := (memArc r _).mpr hxy
  rw [← eq] at hin
  exact ((memArc _ _).mp hin).2 ⟨hx, hy⟩

end ModuleErasure
```
