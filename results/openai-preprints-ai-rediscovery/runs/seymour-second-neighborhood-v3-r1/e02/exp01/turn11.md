```lean
namespace HallPrivate

noncomputable def redundant {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) : Finset V := by
  classical
  exact (firstNeighbors r v).filter (fun x =>
    ∀ b ∈ secondNeighbors r v, ∃ a, a ≠ x ∧ r v a ∧ r a b)

theorem private_witness {V : Type} [Fintype V] {r : V → V → Prop} {v x : V}
    (hx : x ∈ firstNeighbors r v) (hn : x ∉ redundant r v) :
    ∃ b ∈ secondNeighbors r v, r x b ∧ ∀ a, r v a → r a b → a = x := by
  classical
  have hn' : ¬ ∀ b ∈ secondNeighbors r v, ∃ a, a ≠ x ∧ r v a ∧ r a b :=
    fun h => hn (Finset.mem_filter.mpr ⟨hx, h⟩)
  push_neg at hn'
  obtain ⟨b, hb, huniq⟩ := hn'
  have hu (a : V) (hva : r v a) (hab : r a b) : a = x := by
    by_contra hne
    exact huniq a hne hva hab
  have hp : ∃ a, r v a ∧ r a b := by
    simpa only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact hb.2.2
  obtain ⟨a, hva, hab⟩ := hp
  exact ⟨b, hb, hu a hva hab ▸ hab, hu⟩

theorem private_injection {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) {v u : V} (hvu : r v u) :
    (firstNeighbors r u \ redundant r v).card ≤ (secondNeighbors r v).card := by
  classical
  let F := firstNeighbors r v
  let M := redundant r v
  let E := firstNeighbors r u
  let S := secondNeighbors r v
  have mf (a b : V) : b ∈ firstNeighbors r a ↔ r a b := by simp [firstNeighbors]
  have hw (x : V) (hx : x ∈ F ∧ x ∉ M) :
      ∃ b ∈ S, r x b ∧ ∀ a, r v a → r a b → a = x :=
    private_witness hx.1 hx.2
  let g (x : V) : V := if hx : x ∈ F ∧ x ∉ M then (hw x hx).choose else x
  have hg (x : V) (hx : x ∈ F ∧ x ∉ M) :
      g x ∈ S ∧ r x (g x) ∧ ∀ a, r v a → r a (g x) → a = x := by
    simpa only [g, dif_pos hx] using (hw x hx).choose_spec
  have hfix (x : V) (hx : x ∉ F) : g x = x := by simp [g, hx]
  have hmiss (x : V) (hx : x ∈ F ∧ x ∉ M) (he : x ∈ E) : ¬ r u (g x) := by
    intro hux
    have eq := (hg x hx).2.2 u hvu hux
    exact hr.loopless x (eq ▸ (mf u x).mp he)
  change (E \ M).card ≤ S.card
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    obtain ⟨he, hm⟩ := Finset.mem_sdiff.mp hx
    by_cases hf : x ∈ F
    · exact (hg x ⟨hf, hm⟩).1
    · rw [hfix x hf]
      have hux := (mf u x).mp he
      have hne : x ≠ v := fun eq => hr.asymmetric hvu (eq ▸ hux)
      have hn : ¬ r v x := fun hvx => hf ((mf v x).mpr hvx)
      simpa only [S, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using
        (show x ≠ v ∧ ¬ r v x ∧ ∃ a, r v a ∧ r a x from ⟨hne, hn, u, hvu, hux⟩)
  · intro x hx y hy eq
    obtain ⟨hex, hmx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hey, hmy⟩ := Finset.mem_sdiff.mp hy
    by_cases hfx : x ∈ F
    · by_cases hfy : y ∈ F
      · apply (hg y ⟨hfy, hmy⟩).2.2 x ((mf v x).mp hfx)
        rw [← eq]
        exact (hg x ⟨hfx, hmx⟩).2.1
      · rw [hfix y hfy] at eq
        exact (hmiss x ⟨hfx, hmx⟩ hex (eq.symm ▸ (mf u y).mp hey)).elim
    · by_cases hfy : y ∈ F
      · rw [hfix x hfx] at eq
        exact (hmiss y ⟨hfy, hmy⟩ hey (eq ▸ (mf u x).mp hex)).elim
      · simpa only [hfix x hfx, hfix y hfy] using eq

theorem common_redundant_bound {V : Type} [Fintype V] [DecidableEq V]
    {r : V → V → Prop} (hr : IsOriented r) {v u : V} (hvu : r v u) :
    (firstNeighbors r u).card ≤ (secondNeighbors r v).card +
      (firstNeighbors r u ∩ redundant r v).card := by
  classical
  let E := firstNeighbors r u
  let M := redundant r v
  have he : E = (E \ M) ∪ (E ∩ M) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hc : E.card ≤ (E \ M).card + (E ∩ M).card := calc
    E.card = ((E \ M) ∪ (E ∩ M)).card := congrArg Finset.card he
    _ ≤ _ := Finset.card_union_le _ _
  exact hc.trans (Nat.add_le_add_right (private_injection hr hvu) _)

end HallPrivate
```
