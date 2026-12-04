```lean
namespace FrozenSignature

variable {I : Type} [DecidableEq I]

def Squares (f : Finset I → Bool) : Prop :=
  ∀ A i j, f A = true → f (insert i A) = true → f (insert j A) = true →
    f (insert i (insert j A)) = true

def OneRepair (f : Finset I → Bool) : Prop :=
  ∀ A z i j, f A = true → f (insert z A) = false →
    f (insert i (insert z A)) = true → f (insert j (insert z A)) = true → i = j

def guards (f : Finset I → Bool) (D A : Finset I) : Finset I :=
  D.filter fun z => f (insert z A) = false

private theorem deny {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

private theorem fill (f : Finset I → Bool) (sq : Squares f)
    (S A : Finset I) (ha : f A = true)
    (hs : ∀ i ∈ S, f (insert i A) = true) : f (A ∪ S) = true := by
  induction S using Finset.induction_on generalizing A with
  | empty => simpa using ha
  | @insert i S hi ih =>
    have hai := hs i (Finset.mem_insert_self _ _)
    have h := ih (insert i A) hai (by
      intro j hj
      exact sq A j i ha (hs j (Finset.mem_insert_of_mem hj)) hai)
    simpa only [Finset.insert_union, Finset.union_insert] using h

private theorem sheet_laws (f : Finset I → Bool) (sq : Squares f) (one : OneRepair f)
    (A U : Finset I) (ha : f A = true) (clean : ∀ i ∈ U, f (insert i A) = true)
    (z : I) :
    let p := fun S : Finset I => f (insert z (A ∪ S)) = true
    (∀ S T, S ⊆ T → T ⊆ U → p S → p T) ∧
    (∀ S ⊆ U, ¬p S → ∀ i ∈ U, ∀ j ∈ U, p (insert i S) → p (insert j S) → i = j) := by
  dsimp only
  have full (S : Finset I) (hs : S ⊆ U) : f (A ∪ S) = true :=
    fill f sq S A ha (fun i hi => clean i (hs hi))
  constructor
  · intro S T hST hTU h
    have hSU := hST.trans hTU
    have good := fill f sq T (insert z (A ∪ S)) h (by
      intro i hi
      apply sq (A ∪ S) i z (full S hSU) _ h
      simpa only [Finset.union_insert] using
        full (insert i S) (Finset.insert_subset (hTU hi) hSU))
    have e : S ∪ T = T := by
      ext i
      simp only [Finset.mem_union]
      exact ⟨fun v => v.elim (fun hi => hST hi) id, Or.inr⟩
    simpa only [Finset.insert_union, Finset.union_assoc, e] using good
  · intro S hS off i _ j _ hi hj
    apply one (A ∪ S) z i j (full S hS) (deny off)
    · rw [Finset.insert_comm i z]
      simpa only [Finset.union_insert] using hi
    · rw [Finset.insert_comm j z]
      simpa only [Finset.union_insert] using hj

private theorem missed_coatom (U : Finset I) (p : Finset I → Prop)
    (up : ∀ S T, S ⊆ T → T ⊆ U → p S → p T)
    (one : ∀ S ⊆ U, ¬p S → ∀ i ∈ U, ∀ j ∈ U,
      p (insert i S) → p (insert j S) → i = j)
    (top : p U) (S : Finset I) (hs : S ⊆ U) (off : ¬p S) :
    ∃ i ∈ U, i ∉ S ∧ ¬p (U.erase i) := by
  classical
  let F := U.powerset.filter fun T => S ⊆ T ∧ ¬p T
  have mem (T : Finset I) : T ∈ F ↔ T ⊆ U ∧ S ⊆ T ∧ ¬p T := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨M, hm, maximal⟩ := Finset.exists_max_image F (fun T => T.card)
    ⟨S, (mem S).2 ⟨hs, Finset.Subset.rfl, off⟩⟩
  obtain ⟨hMU, hSM, hn⟩ := (mem M).1 hm
  have grow (i : I) (hi : i ∈ U) (ni : i ∉ M) : p (insert i M) := by
    by_contra bad
    have h := maximal (insert i M) ((mem _).2
      ⟨Finset.insert_subset hi hMU, hSM.trans (Finset.subset_insert _ _), bad⟩)
    simp [ni] at h
  obtain ⟨i, hi, ni⟩ : ∃ i ∈ U, i ∉ M := by
    by_contra! h
    have eq := Finset.Subset.antisymm hMU (fun t ht => h t ht)
    exact hn (by simpa only [eq] using top)
  refine ⟨i, hi, fun h => ni (hSM h), ?_⟩
  intro hit
  apply hn
  apply up (U.erase i) M _ hMU hit
  intro j hj
  obtain ⟨hne, hjU⟩ := Finset.mem_erase.mp hj
  by_contra nj
  exact hne (one M hMU hn j hjU i hi (grow j hjU nj) (grow i hi ni))

/-- On the cube of initially permitted additions, a guard that can ever be
repaired has an exact trigger: it is repaired iff every bit of its trigger
has been added. -/
theorem principal_trigger (f : Finset I → Bool) (sq : Squares f) (one : OneRepair f)
    (A U : Finset I) (ha : f A = true) (clean : ∀ i ∈ U, f (insert i A) = true)
    (z : I) (top : f (insert z (A ∪ U)) = true) :
    ∃ K ⊆ U, ∀ S ⊆ U, f (insert z (A ∪ S)) = true ↔ K ⊆ S := by
  classical
  let p := fun S : Finset I => f (insert z (A ∪ S)) = true
  obtain ⟨up, un⟩ := sheet_laws f sq one A U ha clean z
  let K := U.filter fun i => ¬p (U.erase i)
  refine ⟨K, Finset.filter_subset _ _, ?_⟩
  intro S hs
  constructor
  · intro hit i hi
    have no := (Finset.mem_filter.mp hi).2
    by_contra ni
    apply no
    apply up S (U.erase i) _ (Finset.erase_subset _ _) hit
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => ni (e ▸ hj), hs hj⟩
  · intro sub
    by_contra off
    obtain ⟨i, hi, ni, bad⟩ := missed_coatom U p up un top S hs off
    exact ni (sub (Finset.mem_filter.mpr ⟨hi, bad⟩))

/-- At each accepting seed, fixing at most two coordinates per initial
guard suffices to freeze the *entire* guard signature. The coordinates
are the guards themselves and one mandatory trigger bit per repairable
guard. No stability hypothesis is needed. -/
theorem freeze_signature (f : Finset I → Bool) (sq : Squares f) (one : OneRepair f)
    (D A : Finset I) (ha : f A = true) :
    ∃ H ⊆ D, H.card ≤ 2 * (guards f D A).card ∧
      ∀ T ⊆ D, Disjoint T H →
        f (A ∪ T) = true ∧ guards f D (A ∪ T) = guards f D A := by
  classical
  let G := guards f D A
  let U := D \ G
  have clean (i : I) (hi : i ∈ U) : f (insert i A) = true := by
    obtain ⟨hiD, hn⟩ := Finset.mem_sdiff.mp hi
    by_contra bad
    exact hn (Finset.mem_filter.mpr ⟨hiD, deny bad⟩)
  let L := G.filter fun z => f (insert z (A ∪ U)) = true
  have veto (k : ↥L) : ∃ i ∈ U, ∀ T ⊆ U, i ∉ T → f (insert k.val (A ∪ T)) = false := by
    obtain ⟨hz, top⟩ := Finset.mem_filter.mp k.property
    have off : f (insert k.val A) = false := (Finset.mem_filter.mp hz).2
    obtain ⟨K, hKU, trigger⟩ := principal_trigger f sq one A U ha clean k.val top
    have hn : K.Nonempty := by
      by_contra h
      have e := Finset.not_nonempty_iff_eq_empty.mp h
      have bad := (trigger ∅ (Finset.empty_subset _)).2 (by simp [e])
      simp [off] at bad
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, hKU hi, fun T hT ni => deny (fun hit => ni ((trigger T hT).1 hit hi))⟩
  choose v hv block using veto
  let E := L.attach.image v
  have heU : E ⊆ U := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hv k
  have heG : E.card ≤ G.card := calc
    E.card ≤ L.attach.card := Finset.card_image_le
    _ = L.card := by simp
    _ ≤ G.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hc := Finset.card_union_le G E
  refine ⟨G ∪ E, Finset.union_subset (Finset.filter_subset _ _)
    (heU.trans Finset.sdiff_subset), ?_, ?_⟩
  · change (G ∪ E).card ≤ 2 * G.card
    omega
  · intro T hTD hd
    have hTU : T ⊆ U := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨hTD hi,
        fun hg => Finset.disjoint_left.mp hd hi (Finset.mem_union_left _ hg)⟩
    refine ⟨fill f sq T A ha (fun i hi => clean i (hTU hi)), ?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨hzD, off⟩ := Finset.mem_filter.mp hz
      by_contra ng
      have zu : z ∈ U := Finset.mem_sdiff.mpr ⟨hzD, ng⟩
      have sub := Finset.insert_subset zu hTU
      have good := fill f sq (insert z T) A ha (fun i hi => clean i (sub hi))
      simp only [Finset.union_insert, off, Bool.false_eq_true] at good
    · intro hz
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, ?_⟩
      by_cases hl : z ∈ L
      · let k : ↥L := ⟨z, hl⟩
        apply block k T hTU
        intro hit
        have he : v k ∈ E := Finset.mem_image.mpr ⟨k, by simp, rfl⟩
        exact Finset.disjoint_left.mp hd hit (Finset.mem_union_right _ he)
      · apply deny
        intro hit
        have top := (sheet_laws f sq one A U ha clean z).1 T U hTU Finset.Subset.rfl hit
        exact hl (Finset.mem_filter.mpr ⟨hz, top⟩)

end FrozenSignature
```
