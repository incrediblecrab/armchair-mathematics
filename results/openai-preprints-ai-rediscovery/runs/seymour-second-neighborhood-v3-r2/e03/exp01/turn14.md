```lean
namespace BallFive

noncomputable def row (s : ℕ → ℕ → Prop) (n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (s i)

noncomputable def targets (s : ℕ → ℕ → Prop) (n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun z => ¬ s i z ∧
    ∃ u ∈ Finset.range n, s i u ∧ s u z)

def model (m : ℕ) (s : ℕ → ℕ → Prop) : Prop :=
  IsOriented s ∧
  (∀ i < 5, 5 ≤ (row s (5+m) i).card) ∧
  (∀ i < 5, (targets s (5+m) i).card < (row s (5+m) i).card) ∧
  (∀ i < 5, ∀ j < m, s i (5+j) →
    (targets s (5+m) i).card + 5 < (row s (5+m) i).card + (row s (5+m) (5+j)).card)

theorem enumerate {V : Type} [DecidableEq V] (v : V) (A B : Finset V)
    (hA : A.card = 5) (hd : Disjoint A B) :
    ∃ f : ℕ → V,
      (∀ i < 5, f i ∈ A) ∧ (∀ j < B.card, f (5+j) ∈ B) ∧
      (Finset.range (5+B.card)).image f = A ∪ B ∧
      Set.InjOn f (↑(Finset.range (5+B.card)) : Set ℕ) := by
  classical
  let a : Fin 5 ≃ ↥A := (Finset.equivFinOfCardEq hA).symm
  let b : Fin B.card ≃ ↥B := (Finset.equivFinOfCardEq rfl).symm
  let f (i : ℕ) : V :=
    if hi : i < 5 then (a ⟨i, hi⟩).val
    else if hj : i-5 < B.card then (b ⟨i-5, hj⟩).val else v
  have fa (i : Fin 5) : f i.val = (a i).val := by simp [f, i.isLt]
  have fb (j : Fin B.card) : f (5+j.val) = (b j).val := by simp [f, j.isLt]
  have ha (i : ℕ) (hi : i < 5) : f i ∈ A := by
    rw [fa (⟨i, hi⟩ : Fin 5)]
    exact (a _).property
  have hb (j : ℕ) (hj : j < B.card) : f (5+j) ∈ B := by
    rw [fb (⟨j, hj⟩ : Fin B.card)]
    exact (b _).property
  have eqim : (Finset.range (5+B.card)).image f = A ∪ B := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hi' := Finset.mem_range.mp hi
      by_cases h : i < 5
      · exact Finset.mem_union.mpr (.inl (ha i h))
      · have hj : i-5 < B.card := by omega
        have he : 5+(i-5) = i := by omega
        exact Finset.mem_union.mpr (.inr (he ▸ hb (i-5) hj))
    · intro hz
      rcases Finset.mem_union.mp hz with h | h
      · let i := a.symm (⟨z, h⟩ : ↥A)
        apply Finset.mem_image.mpr
        exact ⟨i.val, Finset.mem_range.mpr (by have := i.isLt; omega),
          (fa i).trans (by simp [i])⟩
      · let j := b.symm (⟨z, h⟩ : ↥B)
        apply Finset.mem_image.mpr
        exact ⟨5+j.val, Finset.mem_range.mpr (by have := j.isLt; omega),
          (fb j).trans (by simp [j])⟩
  refine ⟨f, ha, hb, eqim, ?_⟩
  apply Finset.card_image_iff.mp
  rw [eqim, Finset.card_union_of_disjoint hd, hA, Finset.card_range]

theorem bad_children_model {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (v : V) (hv : (firstNeighbors r v).card = 5)
    (hmin : ∀ x, 5 ≤ (firstNeighbors r x).card)
    (hbad : ∀ a ∈ firstNeighbors r v, (secondNeighbors r a).card < (firstNeighbors r a).card) :
    ∃ s, model (secondNeighbors r v).card s := by
  classical
  let N := firstNeighbors r
  let T := secondNeighbors r
  let A := N v
  let B := T v
  let S := A ∪ B
  let n := 5+B.card
  have nm (x z : V) : z ∈ N x ↔ r x z := by simp [N, firstNeighbors]
  have path {x u z : V} (hu : u ∈ N x) (hz : z ∈ N u) (hn : z ∉ N x) :
      z ∈ T x := by
    have e := (nm _ _).1 hu
    have g := (nm _ _).1 hz
    refine (template_mem_secondNeighbors r _ _).2 ⟨?_, fun h => hn ((nm _ _).2 h), u, e, g⟩
    rintro rfl
    exact hr.asymmetric e g
  have closed {a : V} (ha : a ∈ A) : N a ⊆ S := by
    intro z hz
    by_cases h : z ∈ A
    · exact Finset.mem_union.mpr (.inl h)
    · exact Finset.mem_union.mpr (.inr (path ha hz h))
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun z ha hb =>
    ((template_mem_secondNeighbors r v z).1 hb).2.1 ((nm _ _).1 ha)
  obtain ⟨f, fa, _, himage, hinj⟩ := enumerate v A B hv hd
  let s := fun i j => r (f i) (f j)
  have enumerated (z : V) : z ∈ S ↔ ∃ k ∈ Finset.range n, f k = z := by
    change z ∈ A ∪ B ↔ _
    rw [← himage, Finset.mem_image]
  have mass (U : Finset ℕ) (D : Finset V)
      (hm : ∀ k, k ∈ U ↔ k ∈ Finset.range n ∧ f k ∈ D) :
      U.card = (D ∩ S).card := by
    have sub : U ⊆ Finset.range n := fun i hi => ((hm i).1 hi).1
    have eqim : U.image f = D ∩ S := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hir, hid⟩ := (hm i).1 hi
        exact Finset.mem_inter.mpr ⟨hid, (enumerated _).2 ⟨i, hir, rfl⟩⟩
      · intro hz
        obtain ⟨hzd, hzs⟩ := Finset.mem_inter.mp hz
        obtain ⟨k, hkr, hkz⟩ := (enumerated z).1 hzs
        exact Finset.mem_image.mpr ⟨k, (hm k).2 ⟨hkr, hkz ▸ hzd⟩, hkz⟩
    rw [← eqim]
    exact (Finset.card_image_of_injOn
      (fun i hi j hj h => hinj (sub hi) (sub hj) h)).symm
  have rr (i : ℕ) : (row s n i).card = (N (f i) ∩ S).card := by
    apply mass
    intro k
    simp [row, s, nm]
  have ra (i : ℕ) (hi : i < 5) : (row s n i).card = (N (f i)).card := by
    rw [rr, Finset.inter_eq_left.mpr (closed (fa i hi))]
  have tt (i : ℕ) (hi : i < 5) : (targets s n i).card = (T (f i) ∩ S).card := by
    apply mass
    intro k
    constructor
    · intro hk
      obtain ⟨hkr, hn, u, _, h₁, h₂⟩ := Finset.mem_filter.mp hk
      exact ⟨hkr, path ((nm _ _).2 h₁) ((nm _ _).2 h₂) (fun h => hn ((nm _ _).1 h))⟩
    · rintro ⟨hkr, ht⟩
      obtain ⟨_, hn, u, h₁, h₂⟩ := (template_mem_secondNeighbors r _ _).1 ht
      obtain ⟨j, hj, hj'⟩ := (enumerated _).1 (closed (fa i hi) ((nm _ _).2 h₁))
      apply Finset.mem_filter.mpr
      exact ⟨hkr, hn, j, hj, by simpa only [s, hj'] using h₁,
        by simpa only [s, hj'] using h₂⟩
  refine ⟨s, ⟨fun i => hr.loopless (f i), fun {_ _} h => hr.asymmetric h⟩, ?_, ?_, ?_⟩
  · intro i hi
    change 5 ≤ (row s n i).card
    rw [ra i hi]
    exact hmin _
  · intro i hi
    change (targets s n i).card < (row s n i).card
    rw [tt i hi, ra i hi]
    exact (Finset.card_le_card Finset.inter_subset_left).trans_lt (hbad _ (fa i hi))
  · intro i hi j _ he
    change (targets s n i).card + 5 < (row s n i).card + (row s n (5+j)).card
    rw [tt i hi, ra i hi, rr]
    let a := f i
    let b := f (5+j)
    let E := N b \ S
    have cover : N b ⊆ (N b ∩ S) ∪ E := by
      intro z hz
      by_cases h : z ∈ S
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hz, h⟩))
    have cap := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have extSub : E ⊆ T a := by
      intro z hz
      obtain ⟨hbz, hout⟩ := Finset.mem_sdiff.mp hz
      exact path ((nm _ _).2 he) hbz (fun h => hout (closed (fa i hi) h))
    have dis : Disjoint (T a ∩ S) E := Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).2
    have sum := Finset.card_le_card (Finset.union_subset
      (show T a ∩ S ⊆ T a from Finset.inter_subset_left) extSub)
    rw [Finset.card_union_of_disjoint dis] at sum
    have h₅ : 5 ≤ (N b).card := hmin _
    have hlt : (T a).card < (N a).card := hbad _ (fa i hi)
    change (T a ∩ S).card + 5 < (N a).card + (N b ∩ S).card
    omega

end BallFive
```
