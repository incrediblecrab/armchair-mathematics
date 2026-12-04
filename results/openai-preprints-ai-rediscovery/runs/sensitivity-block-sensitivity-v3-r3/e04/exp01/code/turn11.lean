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

namespace GuardPacking

open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def cls (G : Fin m → Finset I) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => G j = G i

-- Some row pays, in guard coordinates, for all rows outside its class.
theorem crowded (hm : 0 < m) (B G : Fin m → Finset I)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (sep : ∀ i j, G i ≠ G j →
      2 ≤ (G i ∩ B j).card + (G j ∩ B i).card) :
    ∃ i, m ≤ (cls G i).card + (G i).card := by
  classical
  let c (i j : Fin m) := (G i ∩ B j).card
  let D (i : Fin m) := Finset.univ \ cls G i
  have budget (i : Fin m) : ∑ j, c i j ≤ (G i).card := by
    calc
      _ = (Finset.univ.biUnion (fun j => G i ∩ B j)).card := by
        symm
        apply Finset.card_biUnion
        intro j hj k hk ne
        exact (dis j k ne).mono Finset.inter_subset_right Finset.inter_subset_right
      _ ≤ _ := Finset.card_le_card (by
        intro x hx
        obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_inter.mp hj).1)
  have cross (i : Fin m) : 2 * (D i).card ≤ ∑ j, (c i j + c j i) := by
    calc
      _ = ∑ _j ∈ D i, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ D i, (c i j + c j i) := by
        apply Finset.sum_le_sum
        intro j hj
        apply sep
        intro he
        exact (Finset.mem_sdiff.mp hj).2 (by simp [cls, he])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cross i)
  simp_rw [Finset.sum_add_distrib] at upper
  have swap : (∑ i, ∑ j, c j i) = ∑ i, ∑ j, c i j := Finset.sum_comm
  rw [swap, ← Finset.mul_sum] at upper
  have bud := Finset.sum_le_sum (s := Finset.univ) (fun i _ => budget i)
  by_contra! hn
  have less (i : Fin m) : (G i).card < (D i).card := by
    have hh := hn i
    simp [D, Finset.card_sdiff_of_subset] 
    omega
  have strict : (∑ i, (G i).card) < ∑ i, (D i).card :=
    Finset.sum_lt_sum (fun i _ => (less i).le)
      ⟨⟨0,hm⟩, Finset.mem_univ _, less _⟩
  omega

def up (f : Finset I → Bool) (X : Finset I) : Finset I :=
  (Finset.univ \ X).filter fun k => f (insert k X) ≠ f X

-- Restrict to coordinates outside the common guard. Every row of
-- the class is now a positive certificate. A maximal false site
-- misses a distinct sensitive upward coordinate in each such row.
theorem class_bound (f : Finset I → Bool) (B G : Fin m → Finset I)
    (h0 : f ∅ = false) (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (avoid : ∀ i, Disjoint (B i) (G i))
    (cone : ∀ i X, B i ⊆ X → Disjoint X (G i) → f X = true)
    (K : ℝ) (cap : ∀ X, f X = false → ((up f X).card : ℝ) < K)
    (i : Fin m) : ((cls G i).card : ℝ) < K := by
  classical
  let cubes := Finset.univ.filter fun X : Finset I => Disjoint X (G i) ∧ f X = false
  have mem (X : Finset I) : X ∈ cubes ↔ Disjoint X (G i) ∧ f X = false := by simp [cubes]
  have ne : cubes.Nonempty := ⟨∅, (mem _).mpr (by simp [h0])⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image cubes Finset.card ne
  obtain ⟨hx,fx⟩ := (mem X).mp hX
  have eqG (j : ↥(cls G i)) : G j = G i := (Finset.mem_filter.mp j.property).2
  have missing (j : ↥(cls G i)) : ∃ k ∈ B j, k ∉ X := by
    by_contra! hh
    have cf := cone j X hh (by rw [eqG j]; exact hx)
    rw [fx] at cf
    contradiction
  choose k hk out using missing
  have sens (j : ↥(cls G i)) : k j ∈ up f X := by
    have free : k j ∉ G i := by
      rw [← eqG j]
      exact Finset.disjoint_left.mp (avoid j) (hk j)
    cases e : f (insert (k j) X) with
    | true => simp [up, out j, fx, e]
    | false =>
      have ny := (mem _).mpr (And.intro (by
        apply Finset.disjoint_left.mpr
        intro a ha ga
        rcases Finset.mem_insert.mp ha with h | h
        · exact free (h ▸ ga)
        · exact Finset.disjoint_left.mp hx h ga) e)
      have hh := hmax _ ny
      rw [Finset.card_insert_of_notMem (out j)] at hh
      omega
  let hit (j : ↥(cls G i)) : ↥(up f X) := ⟨k j, sens j⟩
  have inj : Function.Injective hit := by
    intro a b he
    have eq : k a = k b := congrArg Subtype.val he
    apply Subtype.ext
    by_contra hn
    exact Finset.disjoint_left.mp (dis a b hn) (hk a) (eq.symm ▸ hk b)
  have le : (cls G i).card ≤ (up f X).card := by
    simpa using Fintype.card_le_of_injective hit inj
  exact lt_of_le_of_lt (by exact_mod_cast le) (cap X fx)

end GuardPacking



end Problem
