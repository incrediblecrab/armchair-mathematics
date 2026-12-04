```lean
namespace SixPacking

private def mergeAway {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (x : α) : {y : α // y ≠ a} :=
  if hx : x = a then ⟨b, hab.symm⟩ else ⟨x, hx⟩

private theorem mergeAway_injOn {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (s : Finset α) (hs : ¬ (a ∈ s ∧ b ∈ s)) :
    Set.InjOn (mergeAway a b hab) (↑s : Set α) := by
  intro u hu v hv he
  have hval := congrArg Subtype.val he
  by_cases h : u = a <;> by_cases k : v = a
  · exact h.trans k.symm
  · have hb : b = v := by simpa [mergeAway, h, k] using hval
    exact (hs ⟨h ▸ hu, hb.symm ▸ hv⟩).elim
  · have hb : u = b := by simpa [mergeAway, h, k] using hval
    exact (hs ⟨k ▸ hv, hb ▸ hu⟩).elim
  · simpa [mergeAway, h, k] using hval

theorem compress31 {α : Type*} [Fintype α] (A : Fin 32 → Finset α)
    (hA : ∀ i, (A i).card = 6) :
    ∃ c : α → Fin 31, ∀ i, Set.InjOn c (↑(A i) : Set α) := by
  classical
  let Good (n : ℕ) := ∃ c : α → Fin n, ∀ i, Set.InjOn c (↑(A i) : Set α)
  have hex : ∃ n, Good n :=
    ⟨Fintype.card α, Fintype.equivFin α, fun _ => (Fintype.equivFin α).injective.injOn⟩
  let k := Nat.find hex
  obtain ⟨c, hc⟩ : Good k := Nat.find_spec hex
  let T (i : Fin 32) := (A i).image c
  have hT (i : Fin 32) : (T i).card = 6 :=
    (Finset.card_image_iff.mpr (hc i)).trans (hA i)
  have pair (a b : Fin k) (hab : a ≠ b) : ∃ i, a ∈ T i ∧ b ∈ T i := by
    by_contra hn
    let D := {j : Fin k // j ≠ a}
    let e := Fintype.equivFin D
    have hg : Good (Fintype.card D) := by
      refine ⟨fun x => e (mergeAway a b hab (c x)), ?_⟩
      intro i x hx y hy he
      apply hc i hx hy
      exact mergeAway_injOn a b hab (T i) (fun hi => hn ⟨i, hi⟩)
        (Finset.mem_image_of_mem c hx) (Finset.mem_image_of_mem c hy) (e.injective he)
    have hlt : Fintype.card D < k := by
      simpa only [Fintype.card_fin] using
        (Fintype.card_subtype_lt (α := Fin k) (p := fun j => j ≠ a) (x := a) (by simp))
    exact (Nat.not_le_of_lt hlt) (Nat.find_min' hex hg)
  let U := (Finset.univ : Finset (Fin k)).powersetCard 2
  have hs : U ⊆ Finset.univ.biUnion (fun i => (T i).powersetCard 2) := by
    intro p hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    obtain ⟨i, ha, hb⟩ := pair a b hab
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, by simp [hab]⟩⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  have he := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hcount : k.choose 2 ≤ 480 := by
    simpa [U, Finset.card_powersetCard, hT] using he
  have hk : k ≤ 31 := by
    by_contra! h
    have hh : 32 ≤ k := h
    have hm : Nat.choose 32 2 ≤ k.choose 2 := by exact?
    exact (by decide : ¬ Nat.choose 32 2 ≤ 480) (hm.trans hcount)
  exact ⟨fun x => Fin.castLE hk (c x), fun i _ hx _ hy heq =>
    hc i hx hy (Fin.castLE_injective hk heq)⟩

end SixPacking
```
