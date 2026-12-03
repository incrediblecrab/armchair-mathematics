```lean
namespace HallStar

def Mark {V : Type} [Fintype V] (r : V → V → Prop) (v w : V) : Prop :=
  r v w ∧ (firstNeighbors r v).card = (secondNeighbors r v).card + 1 ∧
    ∀ b ∈ secondNeighbors r v, ∃ u, u ≠ w ∧ r v u ∧ r u b

theorem closed_instar_contains_mark {V : Type} [Fintype V] {r : V → V → Prop}
    (hb : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : ∀ q : V → V → Prop, (∀ a b, q a b → r a b) →
      (∃ a b, r a b ∧ ¬ q a b) →
      ∃ v, (firstNeighbors q v).card ≤ (secondNeighbors q v).card)
    (w : V) (S : Finset V) (hne : S.Nonempty) (hin : ∀ a ∈ S, r a w)
    (hcl : ∀ a ∈ S, ∀ b, r a b → r b w → b ∈ S) :
    ∃ v ∈ S, Mark r v w := by
  classical
  let q : V → V → Prop := fun a b => r a b ∧ (a ∈ S → b ≠ w)
  have memF (p : V → V → Prop) (a b : V) : b ∈ firstNeighbors p a ↔ p a b := by
    simp [firstNeighbors]
  have memS (p : V → V → Prop) (a b : V) : b ∈ secondNeighbors p a ↔
      b ≠ a ∧ ¬ p a b ∧ ∃ c, p a c ∧ p c b := by
    simp [secondNeighbors]
  obtain ⟨a, ha⟩ := hne
  have hstrict : ∃ a b, r a b ∧ ¬ q a b :=
    ⟨a, w, hin a ha, fun h => h.2 ha rfl⟩
  obtain ⟨v, hgood⟩ := hmin q (fun _ _ h => h.1) hstrict
  have hs : secondNeighbors q v ⊆ secondNeighbors r v := by
    intro b hb'
    obtain ⟨hbv, hn, u, hvu, hub⟩ := (memS q v b).mp hb'
    refine (memS r v b).mpr ⟨hbv, ?_, u, hvu.1, hub.1⟩
    intro hrb
    apply hn
    refine ⟨hrb, fun hv e => ?_⟩
    subst b
    exact hub.2 (hcl v hv u hvu.1 hub.1) rfl
  have hc := Finset.card_le_card hs
  have hbad := hb v
  have hv : v ∈ S := by
    by_contra hn
    have he : firstNeighbors q v = firstNeighbors r v := by
      ext b
      simp only [memF, q, hn, false_implies, and_true]
    rw [he] at hgood
    omega
  have he : firstNeighbors q v = (firstNeighbors r v).erase w := by
    ext b
    rw [memF, Finset.mem_erase, memF]
    exact ⟨fun h => ⟨h.2 hv, h.1⟩, fun h => ⟨h.2, fun _ => h.1⟩⟩
  have hf := (memF r v w).mpr (hin v hv)
  rw [he, Finset.card_erase_of_mem hf] at hgood
  have heS : secondNeighbors q v = secondNeighbors r v :=
    Finset.eq_of_subset_of_card_le hs (by omega)
  refine ⟨v, hv, hin v hv, by omega, ?_⟩
  intro b hbr
  rw [← heS] at hbr
  obtain ⟨_, _, u, hvu, hub⟩ := (memS q v b).mp hbr
  exact ⟨u, hvu.2 hv, hvu.1, hub.1⟩

end HallStar
```
