```lean
namespace TwoWordSquare

noncomputable def word {I : Type} (A : Finset I) : I → Bool :=
  fun i => decide (i ∈ A)

noncomputable def hits {I : Type} (f : (I → Bool) → Bool)
    (A B : Finset I) : Finset I := by
  classical
  exact B.filter fun i => f (flip (word A) {i}) ≠ true

/-- A square with exactly three accepting vertices, inside the indicated face. -/
def Bend {I : Type} (f : (I → Bool) → Bool) (U : Finset I) : Prop :=
  ∃ z : I → Bool, (∀ i ∉ U, z i = false) ∧
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ f z = true ∧ f (flip z {a}) = true ∧
      f (flip z {b}) ≠ f (flip (flip z {a}) {b})

private theorem add_flip {I : Type} (z : I → Bool) (D : Finset I)
    {i : I} (hi : i ∉ D) :
    flip (flip z D) {i} = flip z (insert i D) := by
  classical
  funext k
  by_cases e : k = i
  · subst k; simp [flip, hi]
  · simp [flip, e]

private theorem walk {I : Type} (f : (I → Bool) → Bool) (U : Finset I)
    (flat : ¬ Bend f U) (z : I → Bool) (hz : ∀ k ∉ U, z k = false)
    (yes : f z = true) (D : Finset I) (sub : D ⊆ U)
    (free : ∀ i ∈ D, f (flip z {i}) = true) :
    f (flip z D) = true ∧
      ∀ i ∈ U, f (flip (flip z D) {i}) = f (flip z {i}) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have e : flip z (∅ : Finset I) = z := by funext i; simp [flip]
    simp only [e]
    exact ⟨yes, fun _ _ => rfl⟩
  | @insert a D ha ih =>
    have small : D ⊆ insert a D := Finset.subset_insert _ _
    have haU := sub (Finset.mem_insert_self a D)
    obtain ⟨old, profile⟩ := ih (small.trans sub) (fun i hi => free i (small hi))
    have edge : f (flip (flip z D) {a}) = true :=
      (profile a haU).trans (free a (Finset.mem_insert_self _ _))
    rw [← add_flip z D ha]
    refine ⟨edge, ?_⟩
    intro b hb
    by_cases hab : a = b
    · subst b
      have twice : flip (flip (flip z D) {a}) {a} = flip z D := by
        funext k
        by_cases e : k = a
        · subst k; simp [flip]
        · simp [flip, e]
      rw [twice, old, free a (Finset.mem_insert_self _ _)]
    · have eq : f (flip (flip (flip z D) {a}) {b}) = f (flip (flip z D) {b}) := by
        by_contra ne
        apply flat
        refine ⟨flip z D, ?_, a, haU, b, hb, hab, old, edge, fun e => ne e.symm⟩
        intro k hk
        have hD : k ∉ D := fun h => hk (sub (small h))
        simp [flip, hD, hz k hk]
      exact eq.trans (profile b hb)

private theorem fill {I : Type} (A B : Finset I) :
    flip (word A) (B \ A) = word (A ∪ B) := by
  classical
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [flip, word, ha, hb]

private theorem directed {I : Type} (f : (I → Bool) → Bool) (A B : Finset I)
    (zero : f (word ∅) = false) (ha : f (word A) = true) (hb : f (word B) = true)
    (quiet : (hits f A B).card = 0) (one : (hits f B A).card ≤ 1) :
    Bend f (A ∪ B) := by
  classical
  by_contra flat
  let U := A ∪ B
  have asub : A ⊆ U := Finset.subset_union_left
  have bsub : B ⊆ U := Finset.subset_union_right
  have outside (T : Finset I) (ht : T ⊆ U) : ∀ i ∉ U, word T i = false := by
    intro i hi
    have hn : i ∉ T := fun h => hi (ht h)
    simp [word, hn]
  have aq (i : I) (hi : i ∈ B) : f (flip (word A) {i}) = true := by
    by_contra ne
    have mem : i ∈ hits f A B := Finset.mem_filter.mpr ⟨hi, ne⟩
    have := Finset.card_pos.mpr ⟨i, mem⟩
    omega
  have wa := walk f U flat (word A) (outside A asub) ha (B \ A)
    (fun _ h => bsub (Finset.mem_sdiff.mp h).1)
    (fun i h => aq i (Finset.mem_sdiff.mp h).1)
  rw [fill] at wa
  have fu : f (word U) = true := wa.1
  let D := A \ B
  have ds : D ⊆ U := fun _ h => asub (Finset.mem_sdiff.mp h).1
  have up : flip (word B) D = word U := by
    simpa [D, U, Finset.union_comm] using fill B A
  have bq (i : I) (hi : i ∈ D) : f (flip (word B) {i}) = true := by
    by_contra ne
    have bad : i ∈ hits f B A :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, ne⟩
    have others (k : I) (hk : k ∈ D.erase i) : f (flip (word B) {k}) = true := by
      by_contra nk
      obtain ⟨hki, hkD⟩ := Finset.mem_erase.mp hk
      have bk : k ∈ hits f B A :=
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hkD).1, nk⟩
      have ss : ({k, i} : Finset I) ⊆ hits f B A := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact bk
        · simpa only [Finset.mem_singleton.mp ht] using bad
      have size := Finset.card_le_card ss
      have two : ({k, i} : Finset I).card = 2 := by simp [hki]
      omega
    obtain ⟨_, profile⟩ := walk f U flat (word B) (outside B bsub) hb (D.erase i)
      ((Finset.erase_subset _ _).trans ds) others
    have ret := profile i (ds hi)
    rw [add_flip _ _ (Finset.notMem_erase i D), Finset.insert_erase hi, up, fu] at ret
    exact ne ret.symm
  have wb := walk f U flat (word B) (outside B bsub) hb D ds bq
  rw [up] at wb
  have allfree (i : I) (hi : i ∈ U) : f (flip (word U) {i}) = true := by
    by_cases h : i ∈ B
    · exact (wa.2 i hi).trans (aq i h)
    · have hm : i ∈ D := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_union.mp hi).resolve_right h, h⟩
      exact (wb.2 i hi).trans (bq i hm)
  have last := (walk f U flat (word U) (outside U Finset.Subset.rfl) fu U
    Finset.Subset.rfl allfree).1
  have empty : flip (word U) U = word (∅ : Finset I) := by
    funext i
    by_cases h : i ∈ U <;> simp [flip, word, h]
  rw [empty, zero] at last
  contradiction

/-- Two accepting words with at most one cross-hit in total force a
three-accepting square using only coordinates from those two words. -/
theorem square_of_low_traffic {I : Type} (f : (I → Bool) → Bool) (A B : Finset I)
    (zero : f (word ∅) = false) (ha : f (word A) = true) (hb : f (word B) = true)
    (low : (hits f A B).card + (hits f B A).card ≤ 1) :
    Bend f (A ∪ B) := by
  by_cases q : (hits f A B).card = 0
  · exact directed f A B zero ha hb q (by omega)
  · simpa only [Finset.union_comm B A] using
      directed f B A zero hb ha (by omega) (by omega)

end TwoWordSquare
```
