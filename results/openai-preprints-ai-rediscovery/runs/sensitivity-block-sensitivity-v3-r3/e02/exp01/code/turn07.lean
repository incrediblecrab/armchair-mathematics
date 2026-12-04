import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
open scoped Classical

namespace Problem.CubeSAT

theorem flip_erase {I : Type} (x : I → Bool) (B : Finset I) {i : I}
    (hi : i ∈ B) : flip (flip x B) {i} = flip x (B.erase i) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem minimal_block_size {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I)
    (hb : f (flip x B) ≠ f x)
    (hm : ∀ A ⊂ B, f (flip x A) = f x) : B.card ≤ sensitivity f := by
  classical
  calc
    B.card ≤ sensitivityAt f (flip x B) := by
      unfold sensitivityAt
      apply Finset.card_le_card
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [flip_erase x B hi, hm _ (Finset.erase_ssubset hi)]
      exact Ne.symm hb
    _ ≤ sensitivity f :=
      Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

end Problem.CubeSAT

-- from e01/library/l01
namespace Problem.CubeSAT

def edgeMask {w : Nat} (t : BitVec w) (h : Nat) : BitVec w :=
  let lo := BitVec.ofNat w ((2^w - 1) / (2^h + 1))
  t ^^^ (((t &&& lo) <<< h) ||| ((t >>> h) &&& lo))

def noThird {w : Nat} (one two : BitVec w) : List (BitVec w) → Prop
  | [] => True
  | e :: es => (two &&& e) = 0 ∧ noThird (one ||| e) (two ||| (one &&& e)) es

def admissible {w : Nat} (t : BitVec w) (strides : List Nat) : Prop :=
  noThird 0 0 (strides.map (edgeMask t))

theorem sat_three : ∃ t : BitVec 64,
    t.getLsbD 0 = false ∧ t.getLsbD 3 = true ∧
    t.getLsbD 12 = true ∧ t.getLsbD 48 = true ∧
    admissible t [1,2,4,8,16,32] := by
  refine ⟨0x11dd11ddbb88bb88, ?_⟩
  simp only [admissible, List.map, noThird, edgeMask]
  decide

end Problem.CubeSAT

namespace LocalStars

variable {I J : Type} [Fintype I] [Fintype J]
variable {f : (I → Bool) → Bool} {x : I → Bool} {B : J → Finset I}

structure Pack (f : (I → Bool) → Bool) (x : I → Bool) (B : J → Finset I) : Prop where
  sep : ∀ j k, j ≠ k → Disjoint (B j) (B k)
  changes : ∀ j, f (flip x (B j)) ≠ f x

def Least (f : (I → Bool) → Bool) (B : J → Finset I) : Prop :=
  ∀ (y : I → Bool) (D : J → Finset I), Pack f y D →
    (∑ j, (B j).card) ≤ ∑ j, (D j).card

theorem minimize (hw : Pack f x B) :
    ∃ (y : I → Bool) (D : J → Finset I), Pack f y D ∧ Least f D := by
  classical
  let Q : ℕ → Prop := fun t => ∃ (y : I → Bool) (D : J → Finset I),
    Pack f y D ∧ (∑ j, (D j).card) = t
  have hex : ∃ t, Q t := ⟨_, x, B, hw, rfl⟩
  obtain ⟨y, D, hd, hs⟩ := Nat.find_spec hex
  refine ⟨y, D, hd, ?_⟩
  intro z E he
  rw [hs]
  exact Nat.find_min' hex (show Q _ from ⟨z, E, he, rfl⟩)

noncomputable def hits (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem swapFlip (x : I → Bool) (A D : Finset I) :
    flip (flip x A) D = flip (flip x D) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hd : k ∈ D <;> simp [flip, ha, hd]

theorem rejoin (x : I → Bool) (A : Finset I) {i : I} (hi : i ∈ A) :
    flip (flip x {i}) (A.erase i) = flip x A := by
  classical
  funext k
  by_cases h : k = i
  · subst k
    simp [flip, hi]
  · simp [flip, h]

theorem noErase (hw : Pack f x B) (hm : Least f B) {j : J} {i : I}
    (hi : i ∈ B j) (y : I → Bool)
    (here : f (flip y ((B j).erase i)) ≠ f y)
    (away : ∀ k, k ≠ j → f (flip y (B k)) ≠ f y) : False := by
  classical
  let D (k : J) := if k = j then (B k).erase i else B k
  have sub (k : J) : D k ⊆ B k := by
    by_cases h : k = j <;> simp [D, h, Finset.erase_subset]
  have hd : Pack f y D := by
    constructor
    · intro k l h
      exact (hw.sep k l h).mono (sub k) (sub l)
    · intro k
      by_cases h : k = j
      · subst k
        simpa [D] using here
      · simpa [D, h] using away k h
  have lt : (∑ k, (D k).card) < ∑ k, (B k).card := by
    apply Finset.sum_lt_sum (fun k _ => Finset.card_le_card (sub k))
    refine ⟨j, Finset.mem_univ _, ?_⟩
    simpa [D] using Finset.card_lt_card (Finset.erase_ssubset hi)
  exact (not_lt_of_ge (hm y D hd)) lt

theorem inside (hw : Pack f x B) (hm : Least f B) (j : J) :
    B j ⊆ hits f (flip x (B j)) := by
  classical
  intro i hi
  simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [CubeSAT.flip_erase x (B j) hi]
  intro h
  exact noErase hw hm hi x (by rw [h]; exact hw.changes j) (fun k _ => hw.changes k)

-- Lift the endpoint stars jointly with the star at the base. In a
-- minimum-total-size witness, every nonsensitive base direction in a
-- block needs an exterior disagreement at some other endpoint.
theorem covering (hw : Pack f x B) (hm : Least f B) {j : J} {i : I}
    (hi : i ∈ B j) :
    i ∈ hits f x ∨ ∃ k, i ∈ hits f (flip x (B k)) \ B k := by
  classical
  by_cases h : i ∈ hits f x
  · exact Or.inl h
  right
  by_contra hn
  have hbase : f (flip x {i}) = f x := by simpa [hits] using h
  apply noErase hw hm hi (flip x {i})
  · rw [rejoin _ _ hi, hbase]
    exact hw.changes j
  · intro k hk
    have hnotin : i ∉ B k := Finset.disjoint_left.mp (hw.sep j k hk.symm) hi
    have hn' : i ∉ hits f (flip x (B k)) :=
      fun hh => hn ⟨k, Finset.mem_sdiff.mpr ⟨hh, hnotin⟩⟩
    have hh : f (flip (flip x (B k)) {i}) = f (flip x (B k)) := by
      simpa [hits] using hn'
    rw [swapFlip x {i} (B k), hh, hbase]
    exact hw.changes k

end LocalStars



end Problem
