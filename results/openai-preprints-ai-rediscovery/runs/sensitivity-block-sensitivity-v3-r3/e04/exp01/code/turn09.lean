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

namespace HighWeight

variable {I : Type} [Fintype I] [DecidableEq I]

def guard (f : Finset I → Bool) (A : Finset I) : Finset I :=
  Finset.univ.filter fun i => f (insert i A) = false

def Diamond (f : Finset I → Bool) : Prop :=
  ∀ (A : Finset I) (i j : I), f (insert i A) = true → f (insert j A) = true →
    f (insert i (insert j A)) = true

def NoRebound (f : Finset I → Bool) : Prop :=
  ∀ (A : Finset I) (i j : I), f A = true → f (insert i A) = false →
    f (insert j (insert i A)) = false

theorem mem_guard {f : Finset I → Bool} {A : Finset I} {i : I} :
    i ∈ guard f A ↔ f (insert i A) = false := by simp [guard]

theorem stable {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A : Finset I} (ha : f A = true) {i : I} (hi : i ∉ guard f A) :
    f (insert i A) = true ∧ guard f (insert i A) = guard f A := by
  have good (j : I) (hj : j ∉ guard f A) : f (insert j A) = true := by
    cases h : f (insert j A) <;> simp_all [mem_guard]
  refine ⟨good i hi, Finset.ext fun j => ?_⟩
  rw [mem_guard, mem_guard]
  by_cases hj : j ∈ guard f A
  · have h := mem_guard.mp hj
    have hh := hr A j i ha h
    rw [Finset.insert_comm] at hh
    simp [hh, h]
  · have h := good j hj
    simp [h, hd A j i h (good i hi)]

theorem cone {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A : Finset I} (ha : f A = true) (S : Finset I)
    (hs : ∀ i ∈ S, i ∉ guard f A) :
    f (S ∪ A) = true ∧ guard f (S ∪ A) = guard f A := by
  induction S using Finset.induction_on with
  | empty => simpa using ha
  | @insert i S hi ih =>
    obtain ⟨ht, he⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have h := stable hd hr ht (i := i) (by rw [he]; exact hs i (Finset.mem_insert_self ..))
    rw [Finset.insert_union]
    exact ⟨h.1, h.2.trans he⟩

theorem cone_zero {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A S : Finset I} (ha : f A = true) (hz : (S ∩ guard f A).card = 0) :
    f (S ∪ A) = true ∧ guard f (S ∪ A) = guard f A := by
  apply cone hd hr ha
  intro i hi hg
  have hm := Finset.mem_inter.mpr ⟨hi,hg⟩
  rw [Finset.card_eq_zero.mp hz] at hm
  exact Finset.notMem_empty _ hm

theorem cone_one {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A S : Finset I} (ha : f A = true) (ho : (S ∩ guard f A).card = 1) :
    f (S ∪ A) = false := by
  obtain ⟨i, he⟩ := Finset.card_eq_one.mp ho
  have hm : i ∈ S ∩ guard f A := by rw [he]; simp
  obtain ⟨hi, hg⟩ := Finset.mem_inter.mp hm
  obtain ⟨_, eqg⟩ := cone hd hr ha (S.erase i) (by
    intro j hj gj
    have memj := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hj, gj⟩
    rw [he, Finset.mem_singleton] at memj
    exact (Finset.ne_of_mem_erase hj) memj)
  rw [← eqg] at hg
  have hh := mem_guard.mp hg
  rwa [← Finset.insert_union, Finset.insert_erase hi] at hh

theorem separated {f : Finset I → Bool} (hd : Diamond f) (hr : NoRebound f)
    {A B : Finset I} (ha : f A = true) (hb : f B = true) (hne : guard f A ≠ guard f B) :
    2 ≤ (B ∩ guard f A).card + (A ∩ guard f B).card := by
  by_contra! h
  have cases' :
      ((B ∩ guard f A).card = 0 ∧ (A ∩ guard f B).card = 0) ∨
      ((B ∩ guard f A).card = 0 ∧ (A ∩ guard f B).card = 1) ∨
      ((B ∩ guard f A).card = 1 ∧ (A ∩ guard f B).card = 0) := by omega
  rcases cases' with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · have hx := (cone_zero hd hr ha x).2
    have hy := (cone_zero hd hr hb y).2
    rw [Finset.union_comm] at hx
    exact hne (hx.symm.trans hy)
  · have hx := (cone_zero hd hr ha x).1
    have hy := cone_one hd hr hb y
    rw [Finset.union_comm, hy] at hx
    contradiction
  · have hx := cone_one hd hr ha x
    have hy := (cone_zero hd hr hb y).1
    rw [Finset.union_comm, hy] at hx
    contradiction

end HighWeight



end Problem
