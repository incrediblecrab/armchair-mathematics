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

namespace SaturatedStars

variable {I : Type} [Fintype I]

private noncomputable def hits (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private theorem mem_hits {f : (I → Bool) → Bool} {x : I → Bool} {i : I} :
    i ∈ hits f x ↔ f (flip x {i}) ≠ f x := by
  classical
  simp [hits]

private theorem cap (f : (I → Bool) → Bool) (x : I → Bool) :
    (hits f x).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

-- T need not have a disjoint pairing. Every coordinate in T just needs
-- some mate in T forming a sensitive pair at x.
theorem saturated_pair_budget (f : (I → Bool) → Bool) (x : I → Bool)
    (S T : Finset I) (hdis : Disjoint T S) (hs : sensitivity f ≤ S.card)
    (hS : ∀ b ∈ S, f (flip x {b}) ≠ f x)
    (hT : ∀ i ∈ T, f (flip x {i}) = f x)
    (hp : ∀ i ∈ T, ∃ j ∈ T, i ≠ j ∧ f (flip x {i,j}) ≠ f x) :
    T.card ≤ S.card * (sensitivity f - 1) := by
  classical
  let D (b : I) := (hits f (flip x {b})).erase b
  have per (b : I) (hb : b ∈ S) : (D b).card ≤ sensitivity f - 1 := by
    have twice : flip (flip x {b}) {b} = x := by
      funext a
      by_cases he : a = b <;> simp [flip,he]
    have hb' : b ∈ hits f (flip x {b}) := by
      apply mem_hits.mpr
      rw [twice]
      exact Ne.symm (hS b hb)
    simpa [D, Finset.card_erase_of_mem hb'] using
      Nat.sub_le_sub_right (cap f (flip x {b})) 1
  have cover : T ⊆ S.biUnion D := by
    intro i hi
    obtain ⟨j,hj,hij,hpair⟩ := hp i hi
    by_contra hn
    have same (b : I) (hb : b ∈ S) :
        f (flip (flip x {b}) {i}) = f (flip x {b}) := by
      by_contra hdiff
      have hib : i ≠ b := by
        intro he
        subst b
        exact Finset.disjoint_left.mp hdis hi hb
      exact hn (Finset.mem_biUnion.mpr ⟨b,hb,
        Finset.mem_erase.mpr ⟨hib,mem_hits.mpr hdiff⟩⟩)
    have sub : insert j S ⊆ hits f (flip x {i}) := by
      intro b hb
      apply mem_hits.mpr
      rcases Finset.mem_insert.mp hb with he | hb
      · subst b
        have hflip : flip (flip x {i}) {j} = flip x {i,j} := by
          funext a
          by_cases h₁ : a = i
          · subst a
            simp [flip,hij]
          · by_cases h₂ : a = j <;> simp [flip,h₁,h₂]
        rw [hflip,hT i hi]
        exact hpair
      · have comm : flip (flip x {i}) {b} = flip (flip x {b}) {i} := by
          funext a
          by_cases h₁ : a = i <;> by_cases h₂ : a = b <;> simp [flip,h₁,h₂]
        rw [comm,same b hb,hT i hi]
        exact hS b hb
    have bad := (Finset.card_le_card sub).trans (cap f (flip x {i}))
    rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hdis hj)] at bad
    omega
  calc
    T.card ≤ (S.biUnion D).card := Finset.card_le_card cover
    _ ≤ ∑ b ∈ S, (D b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ S, (sensitivity f - 1) := Finset.sum_le_sum per
    _ = _ := by simp

-- A genuine global coloring, not a feasible marginal assignment. Each
-- three-coordinate row has exactly two opposite accepting vertices.
private def row (a b c : Bool) := (a && !b && !c) || (!a && b && c)

private def tab (x : Fin 9 → Bool) :=
  row (x 0) (x 1) (x 2) || row (x 3) (x 4) (x 5) || row (x 6) (x 7) (x 8)

private def toggle (x : Fin 9 → Bool) (i : Fin 9) : Fin 9 → Bool :=
  fun j => if j = i then !(x j) else x j

private def count (x : Fin 9 → Bool) :=
  (Finset.univ.filter fun i => tab (toggle x i) ≠ tab x).card

private theorem count_eq (x : Fin 9 → Bool) : sensitivityAt tab x = count x := by
  classical
  have he (i : Fin 9) : flip x {i} = toggle x i := by
    funext j
    simp [flip,toggle]
  simp only [sensitivityAt,count,he]

private def blocks : Finset (Finset (Fin 9)) :=
  {{0},{1,2},{3},{4,5},{6},{7,8}}

private def mask (B : Finset (Fin 9)) (i : Fin 9) : Bool := decide (i ∈ B)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem table_cap : ∀ a b c d e g h i j : Bool,
    count ![a,b,c,d,e,g,h,i,j] ≤ 3 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem six_check :
    (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
    (∀ B ∈ blocks, B.Nonempty ∧ tab (mask B) ≠ false) := by decide

theorem attained_three_six :
    ∃ f : (Fin 9 → Bool) → Bool, sensitivity f = 3 ∧ 6 ≤ blockSensitivity f := by
  classical
  let z : Fin 9 → Bool := fun _ => false
  have hz : sensitivityAt tab z = 3 := (count_eq z).trans (by decide)
  refine ⟨tab,le_antisymm ?_ ?_,?_⟩
  · unfold sensitivity
    apply Finset.sup_le
    intro x _
    rw [count_eq]
    have he : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8] := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg count he).le.trans (table_cap _ _ _ _ _ _ _ _ _)
  · rw [← hz]
    exact Finset.le_sup (f := sensitivityAt tab) (Finset.mem_univ z)
  · have pin (B : Finset (Fin 9)) (hb : B ∈ blocks) :
        B.Nonempty ∧ tab (flip z B) ≠ tab z := by
      have he : flip z B = mask B := by
        funext i
        by_cases hi : i ∈ B <;> simp [flip,z,mask,hi]
      rw [he]
      exact six_check.2 B hb
    calc
      6 = blocks.card := by decide
      _ ≤ blockSensitivityAt tab z := by
        unfold blockSensitivityAt
        refine Finset.le_sup_of_le (Finset.mem_univ blocks) ?_
        rw [if_pos ⟨six_check.1,pin⟩]
      _ ≤ blockSensitivity tab :=
        Finset.le_sup (f := blockSensitivityAt tab) (Finset.mem_univ z)

end SaturatedStars



end Problem
