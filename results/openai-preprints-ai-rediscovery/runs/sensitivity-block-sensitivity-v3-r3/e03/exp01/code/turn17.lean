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

namespace TwoSingletons

-- W excludes the two singleton directions a,b. At a saturated false
-- vertex both singleton neighbors are true, so no W-neighbor is true.
structure Sheets {I : Type} (F : Finset I → Bool) (a b : I)
    (W D : Finset I) : Prop where
  sub : D ⊆ W
  top : ∀ A ⊆ D, F (insert a A) = true ∧ F (insert b A) = true
  base : ∀ A ⊆ D, F A = false
  outer : ∀ A ⊆ D, ∀ k ∈ W, F (insert k A) = false
  spoil : ∀ k ∈ W \ D, ∃ A ⊆ D,
    F (insert a (insert k A)) = false ∨ F (insert b (insert k A)) = false

theorem maximal_sheets {I : Type} (F : Finset I → Bool) (a b : I) (W : Finset I)
    (zero : F ∅ = false) (single : F {a} = true ∧ F {b} = true)
    (sat : ∀ A ⊆ W, F A = false →
      F (insert a A) = true → F (insert b A) = true →
      ∀ k ∈ W, F (insert k A) = false) :
    ∃ D, Sheets F a b W D := by
  classical
  let good := fun D : Finset I =>
    ∀ A ⊆ D, F (insert a A) = true ∧ F (insert b A) = true
  let S := W.powerset.filter good
  have empty : ∅ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    intro A hA
    have e : A = ∅ := by simpa using hA
    simpa [e] using single
  obtain ⟨D,hD,hmax⟩ := S.exists_max_image Finset.card ⟨∅,empty⟩
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have top : good D := (Finset.mem_filter.mp hD).2
  have base (A : Finset I) : A ⊆ D → F A = false := by
    induction A using Finset.induction_on with
    | empty => exact fun _ => zero
    | @insert k A hk ih =>
      intro h
      have hA : A ⊆ D := fun j hj => h (Finset.mem_insert_of_mem hj)
      exact sat A (hA.trans sub) (ih hA) (top A hA).1 (top A hA).2 k
        (sub (h (Finset.mem_insert_self _ _)))
  refine ⟨D, sub, top, base, ?_, ?_⟩
  · intro A hA
    exact sat A (hA.trans sub) (base A hA) (top A hA).1 (top A hA).2
  · intro k hk
    obtain ⟨hW,hn⟩ := Finset.mem_sdiff.mp hk
    by_contra! h
    have big : insert k D ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hW sub), ?_⟩
      intro A hA
      by_cases ha : k ∈ A
      · have rest : A.erase k ⊆ D := by
          intro j hj
          exact (Finset.mem_insert.mp (hA (Finset.mem_erase.mp hj).2)).resolve_left
            (Finset.mem_erase.mp hj).1
        have pair := h (A.erase k) rest
        simp_all only [Finset.insert_erase, Bool.not_eq_false]
      · apply top
        intro j hj
        exact (Finset.mem_insert.mp (hA hj)).resolve_left (fun e => ha (e ▸ hj))
    have bad := hmax _ big
    simp [hn] at bad

-- A sensitive row avoiding the two singleton bits must consume at
-- least TWO exterior coordinates: the base face and its first shell
-- are both entirely false.
theorem row_cost {I : Type} {F : Finset I → Bool} {a b : I} {W D : Finset I}
    (sh : Sheets F a b W D) (B : Finset I) (hW : B ⊆ W) (hit : F B = true) :
    2 ≤ (B \ D).card := by
  classical
  have miss : ∃ k ∈ B, k ∉ D := by
    by_contra! all
    have h := sh.base B all
    simp [hit] at h
  obtain ⟨k,hk,hkD⟩ := miss
  have more : ∃ j ∈ B.erase k, j ∉ D := by
    by_contra! all
    have h := sh.outer (B.erase k) all k (hW hk)
    simp [Finset.insert_erase hk,hit] at h
  obtain ⟨j,hj,hjD⟩ := more
  exact Finset.one_lt_card.mpr ⟨j, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hj).2,hjD⟩,
    k, Finset.mem_sdiff.mpr ⟨hk,hkD⟩, (Finset.mem_erase.mp hj).1⟩

theorem rows_cost {I J : Type} {F : Finset I → Bool} {a b : I} {W D : Finset I}
    (sh : Sheets F a b W D) (s : Finset J) (B : J → Finset I)
    (hW : ∀ j ∈ s, B j ⊆ W) (hit : ∀ j ∈ s, F (B j) = true)
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)) :
    2 * s.card ≤ (W \ D).card := by
  classical
  let R := fun j => B j \ D
  have ds : (s : Set J).PairwiseDisjoint R := by
    intro i hi j hj hij
    exact (dis i hi j hj hij).mono (Finset.sdiff_subset) (Finset.sdiff_subset)
  have incl : s.biUnion R ⊆ W \ D := by
    intro k hk
    obtain ⟨j,hj,hr⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hr
    exact Finset.mem_sdiff.mpr ⟨hW j hj hb,hn⟩
  calc
    2 * s.card = ∑ _j ∈ s, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ s, (R j).card :=
      Finset.sum_le_sum fun j hj => row_cost sh _ (hW j hj) (hit j hj)
    _ = (s.biUnion R).card := (Finset.card_biUnion ds).symm
    _ ≤ (W \ D).card := Finset.card_le_card incl

end TwoSingletons



end Problem
