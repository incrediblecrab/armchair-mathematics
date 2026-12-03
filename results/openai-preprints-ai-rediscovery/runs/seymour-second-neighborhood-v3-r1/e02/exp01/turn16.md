```lean
namespace HallPaley

abbrev X := Fin 10

def bit (a b : X) : Bool :=
  match (b.val + 11 - a.val) % 11 with
  | 1 | 3 | 4 | 5 | 9 => true
  | _ => false

def r (a b : X) : Prop := bit a b = true

instance (a b : X) : Decidable (r a b) := inferInstanceAs (Decidable (bit a b = true))

def F (a : X) : Finset X := Finset.univ.filter (fun b => bit a b = true)
def ball (U : Finset X) := U ∪ U.biUnion F
def S (a : X) := ball (F a) \ F a
def H : Finset X := {0, 2, 3, 4, 8}
def tri : Finset X := {0, 3, 8}
def stable (U : Finset X) := U ∪ (U \ H).biUnion F
def highF (a : X) := F a ∩ H

theorem memF (a b : X) : b ∈ F a ↔ r a b := by simp [F, r]
theorem oriented : IsOriented r := by
  constructor
  · decide
  · exact (by decide : ∀ a b : X, r a b → ¬ r b a)

theorem real_neighborhoods (a : X) :
    firstNeighbors r a = F a ∧ secondNeighbors r a = S a := by
  classical
  constructor
  · ext b
    simp [F, firstNeighbors, r]
  · ext b
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
      S, ball, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, memF]
    constructor
    · rintro ⟨_, hn, h⟩
      exact ⟨Or.inr h, hn⟩
    · rintro ⟨h, hn⟩
      obtain ⟨u, hau, hub⟩ := h.resolve_left hn
      exact ⟨fun e => oriented.asymmetric hau (e ▸ hub), hn, u, hau, hub⟩

set_option maxRecDepth 100000 in
theorem degrees :
    (∀ v ∈ H, (F v).card = 5 ∧ (S v).card = 4) ∧
    (∀ v ∈ (Finset.univ \ H), (F v).card = 4 ∧ (S v).card = 5) ∧
    (∀ v ∈ H, (highF v).card = 2) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strict_hall :
    ∀ v ∈ H, ∀ U ∈ (F v).powerset, U.Nonempty → U ≠ F v →
      2 * U.card < (ball U).card := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_intermediate_suffices :
    ∀ v ∈ H, ∀ U ∈ (F v).powerset, U ≠ F v → (U \ H).Nonempty →
      2 * U.card ≤ (stable U).card := by
  decide

set_option maxRecDepth 100000 in
theorem high_sink :
    ∀ v ∈ H, ∀ U ∈ (highF v).powerset, U.Nonempty →
      ∃ u ∈ U, Disjoint (F u) U := by
  decide

set_option maxRecDepth 100000 in
theorem cycle_data :
    r 0 3 ∧ r 3 8 ∧ r 8 0 ∧ tri ⊆ H ∧
    (∀ v ∈ H, ∀ x ∈ F v, ball ((F v).erase x) = ball (F v)) ∧
    (∀ w : X, ∃ v ∈ H, w ∈ F v) ∧
    (2 ∈ H \ tri ∧ 2 * ((F 2) \ tri).card ≤ ((ball ((F 2) \ tri)) \ tri).card) := by
  decide

theorem joint_pruning (q : X → X → Prop) (hsub : ∀ a b, q a b → r a b)
    (hlo : ∀ v ∉ H, firstNeighbors q v = F v)
    (halt : ∃ v ∈ H, firstNeighbors q v ≠ F v) :
    ∃ v ∈ H, firstNeighbors q v ≠ F v ∧
      (firstNeighbors q v).card ≤ (secondNeighbors q v).card := by
  classical
  let G := firstNeighbors q
  let A := H.filter (fun v => G v ≠ F v)
  have hA (v : X) : v ∈ A ↔ v ∈ H ∧ G v ≠ F v := Finset.mem_filter
  have mg (v w : X) : w ∈ G v ↔ q v w := by simp [G, firstNeighbors]
  have subG (v : X) : G v ⊆ F v := fun w hw => (memF v w).mpr (hsub v w ((mg v w).mp hw))
  have via {v u w : X} (hu : u ∈ G v) (hw : w ∈ G u) (hn : w ∉ G v) :
      w ∈ secondNeighbors q v := by
    have hu' := (mg v u).mp hu
    have hw' := (mg u w).mp hw
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => oriented.asymmetric (hsub v u hu') (e ▸ hsub u w hw'),
      fun h => hn ((mg v w).mpr h), u, hu', hw'⟩
  by_cases hx : ∃ v ∈ A, (G v \ H).Nonempty
  · obtain ⟨v, hv, hl⟩ := hx
    obtain ⟨hvH, hne⟩ := (hA v).mp hv
    refine ⟨v, hvH, hne, ?_⟩
    have hs : stable (G v) ⊆ G v ∪ secondNeighbors q v := by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨u, hu, huw⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hug, huH⟩ := Finset.mem_sdiff.mp hu
        by_cases h : w ∈ G v
        · exact Finset.mem_union_left _ h
        · have e : G u = F u := hlo u huH
          exact Finset.mem_union_right _ (via hug (e.symm ▸ huw) h)
    have h₁ := low_intermediate_suffices v hvH (G v) (Finset.mem_powerset.mpr (subG v)) hne hl
    have h₂ := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    change (G v).card ≤ _
    omega
  · obtain ⟨a, ha, he⟩ := halt
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image A (fun v => (G v).card)
      ⟨a, (hA a).mpr ⟨ha, he⟩⟩
    obtain ⟨hvH, hne⟩ := (hA v).mp hv
    refine ⟨v, hvH, hne, ?_⟩
    have hs : G v ⊆ highF v := by
      intro u hu
      refine Finset.mem_inter.mpr ⟨subG v hu, ?_⟩
      by_contra hn
      exact hx ⟨v, hv, u, Finset.mem_sdiff.mpr ⟨hu, hn⟩⟩
    change (G v).card ≤ _
    by_cases hpos : (G v).Nonempty
    · obtain ⟨u, hu, hd⟩ := high_sink v hvH (G v) (Finset.mem_powerset.mpr hs) hpos
      have hh := (Finset.mem_inter.mp (hs hu)).2
      have hsmall : (G v).card ≤ 2 := (Finset.card_le_card hs).trans_eq (degrees.2.2 v hvH)
      have hle : (G v).card ≤ (G u).card := by
        by_cases hua : u ∈ A
        · exact hmin u hua
        · have eq : G u = F u := by
            by_contra hn
            exact hua ((hA u).mpr ⟨hh, hn⟩)
          rw [eq, (degrees.1 u hh).1]
          omega
      exact hle.trans (Finset.card_le_card (show G u ⊆ secondNeighbors q v from
        fun w hw => via hu hw (fun h => Finset.disjoint_left.mp hd (subG u hw) h)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hpos]
      simp

end HallPaley
```
