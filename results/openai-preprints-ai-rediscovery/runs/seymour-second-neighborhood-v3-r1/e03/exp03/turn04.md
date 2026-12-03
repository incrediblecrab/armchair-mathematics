```lean
namespace RingArms

abbrev Vtx (I : Type) := Option (Option I)

-- none is the entrance, some none the exit, and some (some i) an arm.
def E {I : Type} (p : I → I) : Vtx I → Vtx I → Prop
  | none, some (some _) => True
  | some (some _), some none => True
  | some none, none => True
  | some (some i), some (some j) => i = p j
  | _, _ => False

def S {I : Type} (p : I → I) : Vtx I → Vtx I → Prop
  | none, some none => True
  | some none, some (some _) => True
  | some (some _), none => True
  | some (some i), some (some j) => i = p (p j)
  | _, _ => False

private theorem existsV {I : Type} (q : Vtx I → Prop) :
    (∃ u, q u) ↔ q none ∨ q (some none) ∨ ∃ i, q (some (some i)) := by
  constructor
  · rintro ⟨(_ | (_ | i)), h⟩ <;> aesop
  · rintro (h | h | ⟨i,h⟩) <;> exact ⟨_,h⟩

theorem oriented {I : Type} (p : I → I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i) : IsOriented (E p) := by
  constructor
  · rintro (_ | (_ | i)) <;> simp [E] <;> grind
  · rintro (_ | (_ | i)) (_ | (_ | j)) <;> simp [E] <;> grind

theorem memS {I : Type} [Fintype I] [Nonempty I] (p : I → I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i) (u v : Vtx I) :
    v ∈ secondNeighbors (E p) u ↔ S p u v := by
  classical
  rcases u with _ | (_ | i) <;> rcases v with _ | (_ | j) <;>
    simp [secondNeighbors, existsV, E, S] <;> grind

theorem colForm {I : Type} [Fintype I] [Nonempty I] (p : I → I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i) (y : Vtx I → ℤ)
    (v : Vtx I) :
    (∑ u, y u * signedNeighbor (E p) u v) =
    match v with
    | none => y (some none) - ∑ i : I, y (some (some i))
    | some none => (∑ i : I, y (some (some i))) - y none
    | some (some j) => y none - y (some none) +
        y (some (some (p j))) - y (some (some (p (p j)))) := by
  classical
  rcases v with _ | (_ | j) <;>
    simp [Fintype.sum_option, signedNeighbor, firstNeighbors, memS p h₁ h₂,
      E, S, mul_sub, Finset.sum_sub_distrib, mul_ite] <;> ring

end RingArms
```
