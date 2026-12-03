```lean
namespace BlockExample

open _root_.Problem.Problem

def entry {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (a b : V) : ℤ :=
  (if r a b then 1 else 0) -
    (if b ≠ a ∧ ¬ r a b ∧ ∃ c, r a c ∧ r c b then 1 else 0)

theorem entry_eq {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (a b : V) : entry r a b = signedNeighbor r a b := by
  classical
  simp [entry, signedNeighbor, firstNeighbors, secondNeighbors]

abbrev I := Fin 3
abbrev W := Fin 13

def Q (i j : I) : Prop := j = i + 1
instance : DecidableRel Q := fun i j => inferInstanceAs (Decidable (j = i + 1))

def p (a : W) : I := if a.val < 4 then 0 else if a.val < 9 then 1 else 2

def rows : W → List W :=
  ![[4,5,6], [4,7,8], [5,7], [6,7], [9], [10], [11], [12], [9], [0], [1], [2], [3]]

def R (a b : W) : Prop := b ∈ rows a
instance : DecidableRel R := fun a b => inferInstanceAs (Decidable (b ∈ rows a))

def mass : W → ℤ := ![4,2,2,2,3,6,6,6,3,6,6,6,6]
def Z (i : I) (a : W) : ℤ := if p a = i then mass a else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate :
    (∀ i j, Q i j → ¬ Q j i) ∧
    (∀ a b, R a b → Q (p a) (p b)) ∧
    (∀ a, 0 < mass a) ∧
    (∀ i, ∃ a, 0 < Z i a) ∧
    (∀ j, (∑ i, signedNeighbor Q i j) = 0) ∧
    (∀ i b, (∑ a, Z i a * signedNeighbor R a b) ≤ 6 * signedNeighbor Q i (p b)) ∧
    (∀ b, (∑ a, mass a * signedNeighbor R a b) ≤ 0) := by
  simp only [← entry_eq]
  decide

theorem weighted_blowups (T : Type) [Fintype T] (f : T → W) (hf : Function.Surjective f) :
    ∃ a : T,
      (firstNeighbors (fun u v => R (f u) (f v)) a).card ≤
      (secondNeighbors (fun u v => R (f u) (f v)) a).card := by
  obtain ⟨hQ, hmap, hmass, _, _, _, hdual⟩ := certificate
  have asymm (a b : W) (hab : R a b) : ¬ R b a :=
    fun hba => hQ _ _ (hmap _ _ hab) (hmap _ _ hba)
  have hor : IsOriented R := ⟨fun a haa => asymm a a haa haa, fun h => asymm _ _ h⟩
  exact good_of_blowup_dual hor hf mass (fun a => (hmass a).le) ⟨0, hmass 0⟩ hdual

end BlockExample
```
