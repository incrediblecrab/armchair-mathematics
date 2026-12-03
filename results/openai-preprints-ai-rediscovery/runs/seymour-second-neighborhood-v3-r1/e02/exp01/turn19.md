```lean
namespace HallExchange

-- Even subsets containing just one of an owner's two slots obey the
-- full Hall lower bound, capped at the size of the full right side.
theorem capped_slots {I V : Type} [DecidableEq I] [DecidableEq V]
    (F : Finset I) (t : I → Finset V)
    (hall : ∀ U ⊆ F, U ≠ F → 2 * U.card ≤ (U.biUnion t).card)
    (D : Finset (I × Bool)) (hD : ∀ a ∈ D, a.1 ∈ F) :
    min D.card (F.biUnion t).card ≤ (D.biUnion (fun a => t a.1)).card := by
  classical
  let U := D.image Prod.fst
  have hu : U ⊆ F := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    exact hD a ha
  have hs : U.biUnion t ⊆ D.biUnion (fun a => t a.1) := by
    intro w hw
    obtain ⟨i, hi, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_biUnion.mpr ⟨a, ha, hw⟩
  apply le_trans _ (Finset.card_le_card hs)
  by_cases e : U = F
  · rw [e]
    exact min_le_right _ _
  · have hd : D ⊆ U ×ˢ (Finset.univ : Finset Bool) := fun a ha =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
    have hc : D.card ≤ 2 * U.card := by
      simpa [Nat.mul_comm] using Finset.card_le_card hd
    exact (min_le_left _ _).trans (hc.trans (hall U hu e))

-- M is the set of occupied left slots; m maps them onto the eligible rights.
-- From any set Z of free left slots, alternating exchanges can reach every
-- surviving occupied slot even if fewer than |Z| slots are forbidden.
theorem resilient_exchange {I V : Type} [DecidableEq I] [DecidableEq V]
    (L M Z K : Finset I) (t : I → Finset V) (m : I → V)
    (hM : M ⊆ L) (hZ : Z ⊆ L) (hdis : Disjoint Z M) (hsmall : K.card < Z.card)
    (hcover : ∀ i ∈ L, ∀ w ∈ t i, ∃ j ∈ M, m j = w)
    (hcap : ∀ A ⊆ L, min A.card M.card ≤ (A.biUnion t).card) :
    ∀ b ∈ M \ K, ∃ z ∈ Z,
      Relation.ReflTransGen (fun i j => j ∈ M \ K ∧ m j ∈ t i) z b := by
  classical
  let path := Relation.ReflTransGen (fun i j => j ∈ M \ K ∧ m j ∈ t i)
  let D := (M \ K).filter (fun j => ∃ z ∈ Z, path z j)
  let A := Z ∪ D
  let W := D ∪ (M ∩ K)
  have md (i : I) : i ∈ D ↔ i ∈ M \ K ∧ ∃ z ∈ Z, path z i := Finset.mem_filter
  have dM : D ⊆ M := fun i hi => (Finset.mem_sdiff.mp ((md i).mp hi).1).1
  have aL : A ⊆ L := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hZ h
    · exact hM (dM h)
  have reach (i : I) (hi : i ∈ A) : ∃ z ∈ Z, path z i := by
    rcases Finset.mem_union.mp hi with h | h
    · exact ⟨i, h, Relation.ReflTransGen.refl⟩
    · exact ((md i).mp h).2
  have image_bound : A.biUnion t ⊆ W.image m := by
    intro w hw
    obtain ⟨i, hi, hiw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨j, hj, he⟩ := hcover i (aL hi) w hiw
    refine Finset.mem_image.mpr ⟨j, ?_, he⟩
    by_cases hk : j ∈ K
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj, hk⟩)
    · have hkeep := Finset.mem_sdiff.mpr ⟨hj, hk⟩
      obtain ⟨z, hz, hp⟩ := reach i hi
      exact Finset.mem_union_left _ ((md j).mpr
        ⟨hkeep, z, hz, hp.tail ⟨hkeep, he.symm ▸ hiw⟩⟩)
  have bound : min A.card M.card ≤ W.card :=
    (hcap A aL).trans ((Finset.card_le_card image_bound).trans Finset.card_image_le)
  have dis : Disjoint Z D := Finset.disjoint_left.mpr
    fun _ hz hd => Finset.disjoint_left.mp hdis hz (dM hd)
  have ca : A.card = Z.card + D.card := Finset.card_union_of_disjoint dis
  have cw : W.card ≤ D.card + (M ∩ K).card := Finset.card_union_le _ _
  have ck : (M ∩ K).card ≤ K.card :=
    Finset.card_le_card (fun _ h => (Finset.mem_inter.mp h).2)
  intro b hb
  by_contra hn
  obtain ⟨hbM, hbK⟩ := Finset.mem_sdiff.mp hb
  have miss : W ⊆ M.erase b := by
    intro i hi
    rcases Finset.mem_union.mp hi with hd | hk
    · refine Finset.mem_erase.mpr ⟨?_, dM hd⟩
      rintro rfl
      exact hn ((md b).mp hd).2
    · obtain ⟨him, hik⟩ := Finset.mem_inter.mp hk
      exact Finset.mem_erase.mpr ⟨fun e => hbK (e ▸ hik), him⟩
  have cm := Finset.card_le_card miss
  rw [Finset.card_erase_of_mem hbM] at cm
  have pos := Finset.card_pos.mpr ⟨b, hbM⟩
  rcases le_total A.card M.card with h | h
  · rw [min_eq_left h] at bound
    omega
  · rw [min_eq_right h] at bound
    omega

end HallExchange
```
