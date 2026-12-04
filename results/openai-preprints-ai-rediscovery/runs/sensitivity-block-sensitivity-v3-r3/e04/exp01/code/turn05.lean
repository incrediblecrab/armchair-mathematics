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

-- from e03/library/l00
namespace Problem.SaturatedBase

open scoped BigOperators

noncomputable def countOn {I : Type} (D : Finset I) (r : Finset I → Prop) : ℕ := by
  classical
  exact (D.powerset.filter r).card

theorem sheet_budget {I J : Type} (D : Finset I) (E : Finset J)
    (p q : J → Finset I → Prop)
    (mass : ∀ k ∈ E, 2^D.card ≤ 2 * (countOn D (p k) + countOn D (q k)))
    (budget : ∀ A ⊆ D,
      (E.filter fun k => p k A).card + (E.filter fun k => q k A).card ≤ 10) :
    E.card ≤ 20 := by
  classical
  have exchange (r : J → Finset I → Prop) :
      (∑ k ∈ E, countOn D (r k)) =
        ∑ A ∈ D.powerset, (E.filter fun k => r k A).card := by
    simp only [countOn, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have lb := Finset.sum_le_sum mass
  rw [← Finset.mul_sum, Finset.sum_add_distrib, exchange p, exchange q,
    ← Finset.sum_add_distrib] at lb
  have ub := Finset.sum_le_sum (s := D.powerset)
    (fun A hA => budget A (Finset.mem_powerset.mp hA))
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_powerset] at lb ub
  by_contra! h
  have bad := Nat.mul_lt_mul_of_pos_right h (show 0 < 2 ^ D.card by positivity)
  omega

end Problem.SaturatedBase

namespace WeightedSeed

def strideLo (w h : Nat) : BitVec w :=
  BitVec.ofNat w ((2^w - 1) / (2^h + 1))

def dirMask {w : Nat} (t : BitVec w) (up : Bool) (h : Nat) : BitVec w :=
  _root_.Problem.Problem.CubeSAT.edgeMask t h &&&
    (if up then strideLo w h else ~~~(strideLo w h))

def atLeast {w : Nat} : List (BitVec w) → Nat → BitVec w
  | _, 0 => ~~~0
  | [], _+1 => 0
  | e :: es, k+1 => atLeast es (k+1) ||| (e &&& atLeast es k)

def bad {w : Nat} (t : BitVec w) (hs : List Nat)
    (out : Bool) (ab : List (Nat × Nat)) : BitVec w :=
  let ups := hs.map (dirMask t true)
  let dns := hs.map (dirMask t false)
  let sites := if out then t else ~~~t
  sites &&& (ab.foldr (fun z acc => (atLeast ups z.1 &&& atLeast dns z.2) ||| acc) 0)

def pins {w : Nat} (t : BitVec w) (on off : List Nat) : Prop :=
  (on.all (fun i => t.getLsbD i)) = true ∧
  (off.all (fun i => !(t.getLsbD i))) = true

set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem unsat03 (t : BitVec 64) (hp : pins t [3,12,48] [0,1,2,4,8,16,32])
    (h :
      (bad t [1,2,4,8,16,32] false [(3,0)] = 0 ∧
       bad t [1,2,4,8,16,32] true [(3,0),(2,1),(1,2),(0,3)] = 0) ∨
      (bad t [1,2,4,8,16,32] false [(3,0),(2,1),(1,2),(0,3)] = 0 ∧
       bad t [1,2,4,8,16,32] true [(6,0),(4,1),(2,2),(0,3)] = 0) ∨
      (bad t [1,2,4,8,16,32] false [(3,0),(0,1)] = 0 ∧
       bad t [1,2,4,8,16,32] true [(0,3)] = 0)) : False := by
  simp [pins] at hp
  rcases h with h | h | h <;>
    simp only [bad, List.foldr, List.map, dirMask, _root_.Problem.Problem.CubeSAT.edgeMask,
      strideLo, atLeast, Bool.false_eq_true, ite_false, ite_true] at h <;>
    bv_decide (config := { timeout := 180 })

theorem unsat13 (t : BitVec 128)
    (hp : pins t [1,6,24,96] [0,2,4,8,16,32,64])
    (hf : bad t [1,2,4,8,16,32,64] false [(3,0),(1,1),(0,2)] = 0)
    (ht : bad t [1,2,4,8,16,32,64] true [(6,1),(3,2),(0,3)] = 0) : False := by
  simp [pins] at hp
  simp only [bad, List.foldr, List.map, dirMask, _root_.Problem.Problem.CubeSAT.edgeMask,
    strideLo, atLeast, Bool.false_eq_true, ite_false, ite_true] at hf ht
  bv_decide (config := { timeout := 180 })

theorem unsat04 (t : BitVec 256)
    (hp : pins t [3,12,48,192] [0,1,2,4,8,16,32,64,128])
    (hf : bad t [1,2,4,8,16,32,64,128] false [(3,0),(1,1),(0,2)] = 0)
    (ht : bad t [1,2,4,8,16,32,64,128] true [(6,1),(3,2),(0,3)] = 0) : False := by
  have m1 : strideLo 256 1 =
      0x5555555555555555555555555555555555555555555555555555555555555555 := rfl
  have m2 : strideLo 256 2 =
      0x3333333333333333333333333333333333333333333333333333333333333333 := rfl
  have m4 : strideLo 256 4 =
      0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f := rfl
  have m8 : strideLo 256 8 =
      0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff := rfl
  have m16 : strideLo 256 16 =
      0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff := rfl
  have m32 : strideLo 256 32 =
      0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff := rfl
  have m64 : strideLo 256 64 =
      0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff := rfl
  have m128 : strideLo 256 128 = 0xffffffffffffffffffffffffffffffff := rfl
  have edge {w : Nat} (u : BitVec w) (h : Nat) :
      _root_.Problem.Problem.CubeSAT.edgeMask u h =
        u ^^^ (((u &&& strideLo w h) <<< h) ||| ((u >>> h) &&& strideLo w h)) := rfl
  simp [pins] at hp
  simp only [bad, List.foldr, List.map, dirMask, edge, m1, m2, m4, m8, m16,
    m32, m64, m128, atLeast, Bool.false_eq_true, ite_false, ite_true] at hf ht
  clear m1 m2 m4 m8 m16 m32 m64 m128 edge
  bv_decide (config := { timeout := 180 })

end WeightedSeed



end Problem
