```lean
namespace HallRoot

noncomputable def C {V : Type} [Fintype V] (r : V → V → Prop) (T : Finset V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ∈ T ∨ ∃ u ∈ T, r u w)

theorem memC {V : Type} [Fintype V] {r : V → V → Prop} {T : Finset V} {w : V} :
    w ∈ C r T ↔ w ∈ T ∨ ∃ u ∈ T, r u w := by
  classical
  simp [C]

-- M consists of the owners which do not have a private right outside F.
-- The conclusion counts the distinct heads in A entered from its complement.
theorem cut_bound {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (F M : Finset V) (g : ℕ) (hg : (C r F).card + g = 2 * F.card)
    (hall : ∀ T ⊆ F, T ≠ F → 2 * T.card ≤ (C r T).card)
    (priv : ∀ x ∈ F, x ∉ M → ∃ b, b ∉ F ∧ r x b ∧ ∀ z ∈ F, r z b → z = x)
    (A : Finset V) (hA : A ⊆ F) (hne : A.Nonempty) :
    g ≤ (A ∩ M).card + (A ∩ C r (F \ A)).card := by
  classical
  let T := F \ A
  let K := A \ M
  let D := A \ C r T
  have ht : T ⊆ F := Finset.sdiff_subset
  have hta : ∀ {u}, u ∈ T → u ∉ A := fun h => (Finset.mem_sdiff.mp h).2
  have hne' : T ≠ F := by
    obtain ⟨x, hx⟩ := hne
    intro e
    have h : x ∈ T := e.symm ▸ hA hx
    exact hta h hx
  have hmono : C r T ⊆ C r F := by
    intro w hw
    rcases memC.mp hw with h | ⟨z, hz, hzw⟩
    · exact memC.mpr (.inl (ht h))
    · exact memC.mpr (.inr ⟨z, ht hz, hzw⟩)
  have hw (x : V) (hx : x ∈ K) :
      ∃ b, b ∉ F ∧ r x b ∧ ∀ z ∈ F, r z b → z = x :=
    priv x (hA (Finset.mem_sdiff.mp hx).1) (Finset.mem_sdiff.mp hx).2
  let p (x : V) : V := if hx : x ∈ K then (hw x hx).choose else x
  have hp (x : V) (hx : x ∈ K) :
      p x ∉ F ∧ r x (p x) ∧ ∀ z ∈ F, r z (p x) → z = x := by
    simpa only [p, dif_pos hx] using (hw x hx).choose_spec
  let L := C r F \ C r T
  have loss : K.card ≤ (L \ D).card := by
    apply Finset.card_le_card_of_injOn p
    · intro x hx
      have hxA := (Finset.mem_sdiff.mp hx).1
      obtain ⟨hn, hr, hu⟩ := hp x hx
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨memC.mpr (.inr ⟨x, hA hxA, hr⟩), ?_⟩,
        fun h => hn (hA (Finset.mem_sdiff.mp h).1)⟩
      intro h
      rcases memC.mp h with h | ⟨z, hz, hzp⟩
      · exact hn (ht h)
      · exact hta hz ((hu z (ht hz) hzp).symm ▸ hxA)
    · intro x hx y hy e
      apply (hp y hy).2.2 x (hA (Finset.mem_sdiff.mp hx).1)
      rw [← e]
      exact (hp x hx).2.1
  have hdl : D ⊆ L := by
    intro x hx
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨memC.mpr (.inl (hA ha)), hn⟩
  have h₁ : (L \ D).card + D.card = L.card := Finset.card_sdiff_add_card_eq_card hdl
  have h₂ : L.card + (C r T).card = (C r F).card := Finset.card_sdiff_add_card_eq_card hmono
  have h₃ : T.card + A.card = F.card := Finset.card_sdiff_add_card_eq_card hA
  have part (a b : Finset V) : (a \ b).card + (a ∩ b).card = a.card := by
    have e : (a \ b) ∪ (a ∩ b) = a := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hd : Disjoint (a \ b) (a ∩ b) :=
      Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h').2
    rw [← Finset.card_union_of_disjoint hd, e]
  have h₄ : K.card + (A ∩ M).card = A.card := part A M
  have h₅ : D.card + (A ∩ C r T).card = A.card := part A (C r T)
  have h₆ := hall T ht hne'
  change g ≤ (A ∩ M).card + (A ∩ C r T).card
  omega

theorem reachable_from_redundant {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (F M : Finset V) (hM : M ⊆ F)
    (g : ℕ) (hg : (C r F).card + g = 2 * F.card) (hpos : 0 < g)
    (hall : ∀ T ⊆ F, T ≠ F → 2 * T.card ≤ (C r T).card)
    (priv : ∀ x ∈ F, x ∉ M → ∃ b, b ∉ F ∧ r x b ∧ ∀ z ∈ F, r z b → z = x) :
    ∀ x ∈ F, ∃ m ∈ M, Relation.ReflTransGen (fun u w => r u w ∧ w ∈ F) m x := by
  classical
  let path := Relation.ReflTransGen (fun u w => r u w ∧ w ∈ F)
  let A := F.filter (fun x => ¬ ∃ m ∈ M, path m x)
  have ha (x : V) : x ∈ A ↔ x ∈ F ∧ ¬ ∃ m ∈ M, path m x := Finset.mem_filter
  have hm : A ∩ M = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx, hM'⟩ := Finset.mem_inter.mp hx
    exact ((ha x).mp hx).2 ⟨x, hM', Relation.ReflTransGen.refl⟩
  have he : A ∩ C r (F \ A) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx, hr⟩ := Finset.mem_inter.mp hx
    rcases memC.mp hr with h | ⟨z, hz, hzx⟩
    · exact (Finset.mem_sdiff.mp h).2 hx
    · obtain ⟨hzF, hn⟩ := Finset.mem_sdiff.mp hz
      have hp : ∃ m ∈ M, path m z := by
        by_contra h
        exact hn ((ha z).mpr ⟨hzF, h⟩)
      obtain ⟨m, hm', hp⟩ := hp
      exact ((ha x).mp hx).2 ⟨m, hm', hp.tail ⟨hzx, ((ha x).mp hx).1⟩⟩
  intro x hx
  by_contra hn
  have h := cut_bound r F M g hg hall priv A (Finset.filter_subset _ _)
    ⟨x, (ha x).mpr ⟨hx, hn⟩⟩
  rw [hm, he] at h
  simp at h
  omega

end HallRoot
```
