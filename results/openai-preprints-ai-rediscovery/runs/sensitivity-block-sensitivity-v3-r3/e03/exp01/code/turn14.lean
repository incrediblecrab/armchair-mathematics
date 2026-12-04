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

namespace GuardPacking

theorem triangle_cost {J : Type} [DecidableEq J] (s : Finset J)
    (w : J → J → ℕ) (symm : ∀ i j, w i j = w j i)
    (tri : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      2 ≤ w i j + w i k + w j k) :
    s.card * s.card ≤ (∑ i ∈ s, ∑ j ∈ s, w i j) + 2 * s.card := by
  classical
  suffices aux : ∀ n : ℕ, ∀ t : Finset J, t ⊆ s → t.card = n →
      t.card * t.card ≤ (∑ i ∈ t, ∑ j ∈ t, w i j) + 2 * t.card by
    exact aux s.card s Finset.Subset.rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hts hn
    by_cases hz : ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ w i j = 0
    · obtain ⟨i, hi, j, hj, hij, hz⟩ := hz
      let r := (t.erase i).erase j
      have hir : i ∉ r := by simp [r]
      have hjr : j ∉ r := by simp [r]
      have hji : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have ht : insert i (insert j r) = t := by
        dsimp [r]
        rw [Finset.insert_erase hji, Finset.insert_erase hi]
      have hi' : i ∉ insert j r := by simp [hij, hir]
      have hc : t.card = r.card + 2 := by
        calc
          t.card = (insert i (insert j r)).card := congrArg Finset.card ht.symm
          _ = r.card + 2 := by
            rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hjr]
      have sub : r ⊆ t := fun k hk =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      have small := ih r.card (by omega) r (fun k hk => hts (sub hk)) rfl
      have cross (k : J) (hk : k ∈ r) : 2 ≤ w i k + w j k := by
        have hik : i ≠ k := fun he => hir (he.symm ▸ hk)
        have hjk : j ≠ k := fun he => hjr (he.symm ▸ hk)
        simpa only [hz, Nat.zero_add] using
          tri i (hts hi) j (hts hj) k (hts (sub hk)) hij hik hjk
      have out : 2 * r.card ≤ (∑ k ∈ r, w i k) + ∑ k ∈ r, w j k := by
        simpa [Finset.sum_add_distrib, Nat.mul_comm] using Finset.sum_le_sum cross
      have back : 2 * r.card ≤ (∑ k ∈ r, w k i) + ∑ k ∈ r, w k j := by
        simpa only [← symm i, ← symm j] using out
      have split :
          (∑ a ∈ t, ∑ b ∈ t, w a b) =
            w i i + w i j + w j i + w j j +
            (∑ k ∈ r, w i k) + (∑ k ∈ r, w j k) +
            (∑ k ∈ r, w k i) + (∑ k ∈ r, w k j) +
            (∑ a ∈ r, ∑ b ∈ r, w a b) := by
        calc
          _ = ∑ a ∈ insert i (insert j r), ∑ b ∈ insert i (insert j r), w a b := by rw [ht]
          _ = _ := by
            simp only [Finset.sum_insert hi', Finset.sum_insert hjr, Finset.sum_add_distrib]
            omega
      rw [hc, split]
      have expand : (r.card + 2) * (r.card + 2) =
          r.card * r.card + 4 * r.card + 4 := by ring
      rw [expand]
      omega
    · have row (i : J) (hi : i ∈ t) : t.card ≤ (∑ j ∈ t, w i j) + 1 := by
        have hone (j : J) (hj : j ∈ t.erase i) : 1 ≤ w i j := by
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
          by_contra! h
          exact hz ⟨i, hi, j, hmem, hne.symm, by omega⟩
        have lb := Finset.sum_le_sum hone
        simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one] at lb
        have h1 := Finset.sum_erase_add t (w i) hi
        have h2 := Finset.card_erase_add_one hi
        omega
      have hsum := Finset.sum_le_sum row
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one] at hsum
      omega

theorem thirteen_guard_cost (a : Fin 13 → Fin 13 → ℕ)
    (tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      2 ≤ (a i j + a j i) + (a i k + a k i) + (a j k + a k j)) :
    72 ≤ ∑ i, ∑ j, a i j := by
  have bound := triangle_cost Finset.univ (fun i j => a i j + a j i)
    (fun i j => Nat.add_comm _ _)
    (fun i _ j _ k _ => tri i j k)
  have swap : (∑ i : Fin 13, ∑ j : Fin 13, a j i) =
      ∑ i : Fin 13, ∑ j : Fin 13, a i j := Finset.sum_comm
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib, swap] at bound
  omega

end GuardPacking



end Problem
