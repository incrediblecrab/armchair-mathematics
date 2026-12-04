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

theorem hits_le (y : I → Bool) : (hits f y).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)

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
  have he : flip (flip x (B j)) {i} = flip x ((B j).erase i) := by
    funext k
    by_cases h : k = i
    · subst k
      simp [flip, hi]
    · simp [flip, h]
  rw [he]
  intro h
  exact noErase hw hm hi x (by rw [h]; exact hw.changes j) (fun k _ => hw.changes k)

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

theorem cardJoin (D : J → Finset I) (hd : ∀ j k, j ≠ k → Disjoint (D j) (D k)) :
    (Finset.univ.biUnion D).card = ∑ j, (D j).card := by
  classical
  apply Finset.card_biUnion
  intro j _ k _ hjk
  exact hd j k hjk

theorem endpoint_budget (hw : Pack f x B) (hm : Least f B) :
    2 * (∑ j, (B j).card) ≤ sensitivity f + Fintype.card J * sensitivity f := by
  classical
  let E (j : J) := hits f (flip x (B j)) \ B j
  have cov : Finset.univ.biUnion B ⊆ hits f x ∪ Finset.univ.biUnion E := by
    intro i hi
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
    rcases covering hw hm hj with h | ⟨k,h⟩
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h⟩)
  have hc : (∑ j, (B j).card) ≤ (hits f x).card + ∑ j, (E j).card := by
    calc
      _ = (Finset.univ.biUnion B).card := (cardJoin B hw.sep).symm
      _ ≤ _ := Finset.card_le_card cov
      _ ≤ (hits f x).card + (Finset.univ.biUnion E).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left (by apply Finset.card_biUnion_le) _
  have per (j : J) : (E j).card + (B j).card ≤ sensitivity f := by
    calc
      _ = (hits f (flip x (B j))).card :=
        Finset.card_sdiff_add_card_eq_card (inside hw hm j)
      _ ≤ _ := hits_le _
  have he : (∑ j, (E j).card) + (∑ j, (B j).card) ≤ Fintype.card J * sensitivity f := by
    calc
      _ = ∑ j, ((E j).card + (B j).card) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _j : J, sensitivity f := Finset.sum_le_sum (fun j _ => per j)
      _ = _ := by simp
  have hb := hits_le (f := f) x
  omega

theorem base_budget (hw : Pack f x B) :
    2 * Fintype.card J ≤ (∑ j, (B j).card) + sensitivity f := by
  classical
  let T (j : J) := B j ∩ hits f x
  have sub (j : J) : T j ⊆ B j := fun _ h => (Finset.mem_inter.mp h).1
  have dis (j k : J) (h : j ≠ k) : Disjoint (T j) (T k) :=
    (hw.sep j k h).mono (sub j) (sub k)
  have ht : (∑ j, (T j).card) ≤ (hits f x).card := by
    rw [← cardJoin T dis]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_inter.mp hj).2
  have per (j : J) : 2 ≤ (B j).card + (T j).card := by
    have hj := hw.changes j
    have hn : (B j).card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero.mp h] at hj
      apply hj
      apply congrArg f
      funext i
      simp [flip]
    by_cases ho : (B j).card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ho
      rw [hi] at hj
      have hh : i ∈ hits f x := by simpa [hits] using hj
      simp [T, hi, hh]
    · omega
  have h : 2 * Fintype.card J ≤ (∑ j, (B j).card) + ∑ j, (T j).card := by
    calc
      _ = ∑ _j : J, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ j, ((B j).card + (T j).card) := Finset.sum_le_sum (fun j _ => per j)
      _ = _ := Finset.sum_add_distrib
  have hb := hits_le (f := f) x
  omega

theorem pack_bound (hw : Pack f x B) :
    4 * Fintype.card J ≤ 3 * sensitivity f + Fintype.card J * sensitivity f := by
  obtain ⟨y,D,hd,hm⟩ := minimize hw
  have hu := endpoint_budget hd hm
  have hl := base_budget hd
  omega

theorem blockSensitivity_le_square_of_le_three (hs : sensitivity f ≤ 3) :
    blockSensitivity f ≤ (sensitivity f)^2 := by
  classical
  unfold blockSensitivity blockSensitivityAt
  apply Finset.sup_le
  intro y _
  apply Finset.sup_le
  intro blocks _
  split_ifs with h
  · let D (j : ↥blocks) : Finset I := j.val
    have hd : Pack f y D := by
      constructor
      · intro j k hne
        exact h.1 j.val j.property k.val k.property (fun e => hne (Subtype.ext e))
      · intro j
        exact (h.2 j.val j.property).2
    have hb := pack_bound hd
    rw [Fintype.card_coe] at hb
    rcases (show sensitivity f = 0 ∨ sensitivity f = 1 ∨
      sensitivity f = 2 ∨ sensitivity f = 3 by omega) with hz | hz | hz | hz <;>
      rw [hz] at hb ⊢ <;> omega
  · exact Nat.zero_le _

end LocalStars



end Problem
