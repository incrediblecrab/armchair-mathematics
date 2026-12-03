```lean
namespace HallSlack

theorem paired_hall {I V : Type} [Fintype I] [DecidableEq V] (t : I → Finset V) :
    (∀ s : Finset I, 2 * s.card ≤ (s.biUnion t).card) ↔
    ∃ f : I × Bool → V, Function.Injective f ∧ ∀ a, f a ∈ t a.1 := by
  classical
  let t' : I × Bool → Finset V := fun a => t a.1
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' t']
  constructor
  · intro h s
    let u := s.image Prod.fst
    have hs : s ⊆ u ×ˢ (Finset.univ : Finset Bool) := fun a ha =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
    have hu : u.biUnion t ⊆ s.biUnion t' := by
      intro w hw
      obtain ⟨i, hi, hw⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_biUnion.mpr ⟨a, ha, hw⟩
    have hcard := Finset.card_le_card hs
    simp [Nat.mul_comm] at hcard
    exact hcard.trans ((h u).trans (Finset.card_le_card hu))
  · intro h s
    let u := s ×ˢ (Finset.univ : Finset Bool)
    have hu : u.biUnion t' ⊆ s.biUnion t := by
      intro w hw
      obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_biUnion.mpr ⟨a.1, (Finset.mem_product.mp ha).1, hw⟩
    simpa [u, Nat.mul_comm] using (h u).trans (Finset.card_le_card hu)

theorem avoid_iff {I V : Type} [Fintype I] [DecidableEq V] (t : I → Finset V)
    (h : ∀ s : Finset I, 2 * s.card ≤ (s.biUnion t).card) (y : V) :
    (∃ f : I × Bool → V, Function.Injective f ∧ ∀ a, f a ∈ t a.1 ∧ f a ≠ y) ↔
    ∀ s : Finset I, 2 * s.card = (s.biUnion t).card → y ∉ s.biUnion t := by
  classical
  let t' : I → Finset V := fun i => (t i).erase y
  have he (s : Finset I) : s.biUnion t' = (s.biUnion t).erase y := by
    ext z
    simp only [Finset.mem_biUnion, t', Finset.mem_erase]
    aesop
  constructor
  · rintro ⟨f, hf, hm⟩ s hs hy
    have hc := (paired_hall t').mpr ⟨f, hf,
      fun a => Finset.mem_erase.mpr ⟨(hm a).2, (hm a).1⟩⟩ s
    rw [he, Finset.card_erase_of_mem hy] at hc
    have hp := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  · intro ht
    have hc (s : Finset I) : 2 * s.card ≤ (s.biUnion t').card := by
      rw [he]
      by_cases hy : y ∈ s.biUnion t
      · rw [Finset.card_erase_of_mem hy]
        have hn : 2 * s.card ≠ (s.biUnion t).card := fun e => ht s e hy
        have := h s
        omega
      · simpa [Finset.erase_eq_of_notMem hy] using h s
    obtain ⟨f, hf, hm⟩ := (paired_hall t').mp hc
    exact ⟨f, hf, fun a => ⟨(Finset.mem_erase.mp (hm a)).2, (Finset.mem_erase.mp (hm a)).1⟩⟩

theorem tight_union {I V : Type} [DecidableEq I] [DecidableEq V] (t : I → Finset V)
    (h : ∀ s : Finset I, 2 * s.card ≤ (s.biUnion t).card) {a b : Finset I}
    (ha : 2 * a.card = (a.biUnion t).card) (hb : 2 * b.card = (b.biUnion t).card) :
    2 * (a ∪ b).card = ((a ∪ b).biUnion t).card := by
  classical
  have hu : (a ∪ b).biUnion t = a.biUnion t ∪ b.biUnion t := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_union]
    aesop
  have hi : (a ∩ b).biUnion t ⊆ a.biUnion t ∩ b.biUnion t := by
    intro w hw
    obtain ⟨j, hj, hjw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨ha', hb'⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, ha', hjw⟩,
      Finset.mem_biUnion.mpr ⟨j, hb', hjw⟩⟩
  have h₁ := Finset.card_union_add_card_inter a b
  have h₂ := Finset.card_union_add_card_inter (a.biUnion t) (b.biUnion t)
  have h₃ := (h (a ∩ b)).trans (Finset.card_le_card hi)
  have h₄ := h (a ∪ b)
  rw [hu] at h₄ ⊢
  omega

end HallSlack
```
