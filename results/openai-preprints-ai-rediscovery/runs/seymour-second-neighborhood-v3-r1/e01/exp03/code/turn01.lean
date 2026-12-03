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


open scoped Pointwise

namespace TwoOrbit

noncomputable def fiber {G : Type} [Fintype G] (T : Finset (Bool × G)) (i : Bool) :
    Finset G := by
  classical
  exact Finset.univ.filter fun a => (i, a) ∈ T

@[simp] theorem mem_fiber {G : Type} [Fintype G] {T : Finset (Bool × G)}
    {i : Bool} {a : G} : a ∈ fiber T i ↔ (i, a) ∈ T := by
  classical
  simp [fiber]

theorem card_layers {G : Type} [Fintype G] (T : Finset (Bool × G)) (i : Bool) :
    T.card = (fiber T i).card + (fiber T (!i)).card := by
  classical
  let e (j : Bool) : G ↪ Bool × G := ⟨Prod.mk j, fun _ _ h => congrArg Prod.snd h⟩
  have hd : Disjoint ((fiber T i).map (e i)) ((fiber T (!i)).map (e (!i))) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨v, _, eq⟩ := Finset.mem_map.mp hz'
    have h := congrArg Prod.fst eq
    change (!i) = i at h
    cases i <;> contradiction
  have he : T = ((fiber T i).map (e i)) ∪ ((fiber T (!i)).map (e (!i))) := by
    ext ⟨j, a⟩
    cases i <;> cases j <;> simp [e, Finset.mem_map]
  simpa only [Finset.card_union_of_disjoint hd, Finset.card_map] using
    congrArg Finset.card he

theorem opposite_bound {p : ℕ} [Fact p.Prime] (U W : Finset (ZMod p))
    (h : ∀ a ∈ U, -a ∉ W) : U.card + W.card ≤ p := by
  classical
  have hd : Disjoint U (-W) :=
    Finset.disjoint_left.mpr fun a ha hb => h a ha (by simpa using hb)
  simpa [Finset.card_union_of_disjoint hd, ZMod.card] using
    (Finset.card_le_univ (U ∪ -W))

#check ZMod.cauchy_davenport
#check Finset.cauchy_davenport
#check Finset.mem_add
#check Finset.card_insert_of_notMem
#check Finset.card_union_le

theorem cd {p : ℕ} [Fact p.Prime] (U W : Finset (ZMod p))
    (hu : U.Nonempty) (hw : W.Nonempty) :
    min p (U.card + W.card - 1) ≤ (U + W).card := by
  exact?

end TwoOrbit



end Problem
