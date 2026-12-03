```lean
namespace HallPaley

abbrev X := Fin 10

-- Vertex i represents the nonzero residue i+1 modulo 11.
def bit (a b : X) : Bool :=
  match (b.val + 11 - a.val) % 11 with
  | 1 | 3 | 4 | 5 | 9 => true
  | _ => false

def r (a b : X) : Prop := bit a b = true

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
    (∀ v ∈ H, (highF v).card = 2 ∧ ((highF v) ∪ (highF v).biUnion highF).card = 4) := by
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
theorem cycle_data :
    r 0 3 ∧ r 3 8 ∧ r 8 0 ∧ tri ⊆ H ∧
    (∀ v ∈ H, ∀ x ∈ F v, ball ((F v).erase x) = ball (F v)) ∧
    (∀ w : X, ∃ v ∈ H, w ∈ F v) ∧
    (2 ∈ H \ tri ∧ 2 * ((F 2) \ tri).card ≤ ((ball ((F 2) \ tri)) \ tri).card) := by
  decide

end HallPaley
```
