import Mathlib

namespace Problem

structure IsOriented {V : Type} (r : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ r v v
  asymmetric : ∀ {u v}, r u v → ¬ r v u

noncomputable def firstNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (r v)

noncomputable def secondNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

def P : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop), IsOriented r →
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card


private theorem small_neighborhood_structure {V : Type} {r : V → V → Prop}
    (hr : IsOriented r) (A : Finset V) (hsize : A.card ≤ 3)
    (hsucc : ∀ x ∈ A, ∃ y ∈ A, r x y) (a : V) (ha : a ∈ A) :
    ∃ b ∈ A, r a b ∧ (∀ x ∈ A, r a x → x = b) ∧ ∃ c ∈ A, r c a := by
  classical
  obtain ⟨b, hb, hab⟩ := hsucc a ha
  obtain ⟨c, hc, hbc⟩ := hsucc b hb
  have nab : a ≠ b := by
    rintro rfl
    exact hr.loopless _ hab
  have nbc : b ≠ c := by
    rintro rfl
    exact hr.loopless _ hbc
  have nac : a ≠ c := by
    rintro rfl
    exact hr.asymmetric hab hbc
  have sub : ({a, b, c} : Finset V) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    simp [nab, nac, nbc]
  have eqA : ({a, b, c} : Finset V) = A :=
    Finset.eq_of_subset_of_card_le sub (by omega)
  have casesA (x : V) (hx : x ∈ A) : x = a ∨ x = b ∨ x = c := by
    rw [← eqA] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  obtain ⟨d, hd, hcd⟩ := hsucc c hc
  have hca : r c a := by
    rcases casesA d hd with e | e | e
    · exact e ▸ hcd
    · exact False.elim (hr.asymmetric hbc (e ▸ hcd))
    · exact False.elim (hr.loopless c (e ▸ hcd))
  refine ⟨b, hb, hab, ?_, c, hc, hca⟩
  intro x hx hax
  rcases casesA x hx with e | e | e
  · exact False.elim (hr.loopless a (e ▸ hax))
  · exact e
  · exact False.elim (hr.asymmetric hca (e ▸ hax))

theorem exists_good_of_outdegree_le_three {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hsmall : ∃ w, (firstNeighbors r w).card ≤ 3) :
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card := by
  classical
  let N := firstNeighbors r
  let S := secondNeighbors r
  change ∃ v, (N v).card ≤ (S v).card
  by_contra hnone
  have bad (x : V) : (S x).card < (N x).card :=
    lt_of_not_ge (fun h => hnone ⟨x, h⟩)
  have nmem (x y : V) : y ∈ N x ↔ r x y := by simp [N, firstNeighbors]
  have outside {x y z : V} (hxy : r x y) (hyz : r y z) (hout : z ∉ N x) :
      z ∈ S x := by
    have hzx : z ≠ x := by
      rintro rfl
      exact hr.asymmetric hxy hyz
    have hxz : ¬ r x z := fun h => hout ((nmem x z).2 h)
    simpa only [S, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      using (show z ≠ x ∧ ¬ r x z ∧ ∃ u, r x u ∧ r u z from
        ⟨hzx, hxz, y, hxy, hyz⟩)
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun x => (N x).card) Finset.univ_nonempty
  have minimum (x : V) : (N v).card ≤ (N x).card := hmin x (Finset.mem_univ x)
  obtain ⟨w, hw⟩ := hsmall
  have hvsmall : (N v).card ≤ 3 := le_trans (minimum w) hw
  have noSink (x : V) (hdeg : (N x).card = (N v).card) (y : V) (hy : y ∈ N x) :
      ∃ z ∈ N x, r y z := by
    by_contra hn
    have sub : N y ⊆ S x := by
      intro z hz
      have hyz := (nmem y z).1 hz
      exact outside ((nmem x y).1 hy) hyz (fun h => hn ⟨z, h, hyz⟩)
    have hle := Finset.card_le_card sub
    have hge := minimum y
    have hlt := bad x
    omega
  have rigid (a : V) (ha : a ∈ N v) :
      ∃ b ∈ N v, r a b ∧ N a = insert b (S v) ∧ (N a).card = (N v).card := by
    obtain ⟨b, hb, hab, hu, _⟩ :=
      small_neighborhood_structure hr (N v) hvsmall (noSink v rfl) a ha
    have sub : N a ⊆ insert b (S v) := by
      intro z hz
      have haz := (nmem a z).1 hz
      by_cases hin : z ∈ N v
      · exact Finset.mem_insert.mpr (Or.inl (hu z hin haz))
      · exact Finset.mem_insert.mpr (Or.inr (outside ((nmem v a).1 ha) haz hin))
    have cap : (insert b (S v)).card ≤ (S v).card + 1 := Finset.card_insert_le _ _
    have hle := Finset.card_le_card sub
    have hge := minimum a
    have hlt := bad v
    exact ⟨b, hb, hab, Finset.eq_of_subset_of_card_le sub (by omega), by omega⟩
  have hlt := bad v
  have hvpos : 0 < (N v).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hvpos
  obtain ⟨b, hb, hab, hNa, hdeg⟩ := rigid a ha
  obtain ⟨d, _, _, hNb, _⟩ := rigid b hb
  have hba : b ∈ N a := (nmem a b).2 hab
  obtain ⟨_, _, _, _, c, hc, hcb⟩ :=
    small_neighborhood_structure hr (N a) (by omega) (noSink a hdeg) b hba
  rw [hNa, Finset.mem_insert] at hc
  rcases hc with e | hs
  · exact hr.loopless b (e ▸ hcb)
  · have hbc : c ∈ N b := by
      rw [hNb]
      exact Finset.mem_insert.mpr (Or.inr hs)
    exact hr.asymmetric hcb ((nmem b c).1 hbc)



end Problem
