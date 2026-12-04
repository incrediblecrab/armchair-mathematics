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

namespace SaturatedBase

noncomputable def toggle {I : Type} (A : Finset I) (i : I) : Finset I :=
  if i ∈ A then A.erase i else insert i A

theorem toggle_insert_other {I : Type} (A : Finset I) {q i : I}
    (hne : i ≠ q) :
    toggle (insert q A) i = insert q (toggle A i) := by
  classical
  by_cases h : i ∈ A
  · simp [toggle, h, hne, Finset.erase_insert_of_ne hne.symm]
  · simp [toggle, h, hne, Finset.insert_comm]

theorem closed_full {I : Type} (D : Finset I) (p : Finset I → Prop)
    (seed : ∃ A ⊆ D, p A)
    (step : ∀ A ⊆ D, p A → ∀ i ∈ D, p (toggle A i)) :
    ∀ A ⊆ D, p A := by
  classical
  have conn (A : Finset I) : A ⊆ D → (p A ↔ p ∅) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      intro h
      have ha : A ⊆ D := fun j hj => h (Finset.mem_insert_of_mem hj)
      have hd : i ∈ D := h (Finset.mem_insert_self _ _)
      refine Iff.trans ⟨?_, ?_⟩ (ih ha)
      · intro hp
        simpa [toggle, hi] using step _ h hp i hd
      · intro hp
        simpa [toggle, hi] using step _ ha hp i hd
  obtain ⟨B,hB,hp⟩ := seed
  exact fun A hA => (conn A hA).mpr ((conn B hB).mp hp)

noncomputable def countOn {I : Type} (D : Finset I) (p : Finset I → Prop) : ℕ :=
  (D.powerset.filter p).card

theorem countOn_insert {I : Type} {q : I} (D : Finset I) (hq : q ∉ D)
    (p : Finset I → Prop) :
    countOn (insert q D) p = countOn D p + countOn D (fun A => p (insert q A)) := by
  classical
  let L := D.powerset.filter p
  let H := D.powerset.filter fun A => p (insert q A)
  have noQ {A : Finset I} (ha : A ∈ D.powerset) : q ∉ A :=
    fun h => hq (Finset.mem_powerset.mp ha h)
  have he : (insert q D).powerset.filter p = L ∪ H.image (insert q) := by
    ext A
    constructor
    · intro h
      obtain ⟨hA,hp⟩ := Finset.mem_filter.mp h
      have hsub := Finset.mem_powerset.mp hA
      by_cases ha : q ∈ A
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨A.erase q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
          Finset.insert_erase ha⟩
        · intro i hi
          exact (Finset.mem_insert.mp (hsub (Finset.mem_erase.mp hi).2)).resolve_left
            (Finset.mem_erase.mp hi).1
        · simpa only [Finset.insert_erase ha] using hp
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_,hp⟩
        intro i hi
        exact (Finset.mem_insert.mp (hsub hi)).resolve_left (fun e => ha (e ▸ hi))
    · intro h
      rcases Finset.mem_union.mp h with hl | hh
      · obtain ⟨hA,hp⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (fun i hi => Finset.mem_insert_of_mem (Finset.mem_powerset.mp hA hi)),hp⟩
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hh
        obtain ⟨hB,hp⟩ := Finset.mem_filter.mp hB
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_insert _ (Finset.mem_powerset.mp hB)),hp⟩
  have dis : Disjoint L (H.image (insert q)) := by
    refine Finset.disjoint_left.mpr fun A hA hh => ?_
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hh
    exact noQ (Finset.mem_filter.mp hA).1 (Finset.mem_insert_self _ _)
  have inj : Set.InjOn (insert q) (H : Set (Finset I)) := by
    intro A hA B hB e
    have a := noQ (Finset.mem_filter.mp hA).1
    have b := noQ (Finset.mem_filter.mp hB).1
    simpa [a,b] using congrArg (fun S : Finset I => S.erase q) e
  unfold countOn
  rw [he, Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj]

theorem half_density {I : Type} (D : Finset I) (p : Finset I → Prop)
    (seed : ∃ A ⊆ D, p A)
    (cap : ∀ A ⊆ D, p A → ∀ i ∈ D, ∀ j ∈ D,
      ¬p (toggle A i) → ¬p (toggle A j) → i = j) :
    2 ^ D.card ≤ 2 * countOn D p := by
  classical
  induction D using Finset.induction_on generalizing p with
  | empty =>
    have hp : p ∅ := by simpa using seed
    have hall : ∀ A ∈ (∅ : Finset I).powerset, p A := by
      intro A hA
      have e : A = ∅ := by simpa using hA
      simpa only [e] using hp
    unfold countOn
    rw [Finset.filter_true_of_mem hall, Finset.card_powerset]
    simp
  | @insert q D hq ih =>
    let high := fun A : Finset I => p (insert q A)
    have sub (A : Finset I) (hA : A ⊆ D) : A ⊆ insert q D :=
      fun i hi => Finset.mem_insert_of_mem (hA hi)
    have ne (i : I) (hi : i ∈ D) : i ≠ q := fun e => hq (e ▸ hi)
    have c0 (A : Finset I) (hA : A ⊆ D) (hp : p A) :=
      fun i (hi : i ∈ D) j (hj : j ∈ D) =>
        cap A (sub A hA) hp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have c1 (A : Finset I) (hA : A ⊆ D) (hp : high A) (i : I) (hi : i ∈ D)
        (j : I) (hj : j ∈ D) (a : ¬high (toggle A i)) (b : ¬high (toggle A j)) : i = j := by
      apply cap (insert q A) (Finset.insert_subset_insert _ hA) hp i
        (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      · simpa only [toggle_insert_other A (ne i hi)] using a
      · simpa only [toggle_insert_other A (ne j hj)] using b
    have seeds : (∃ A ⊆ D, p A) ∨ (∃ A ⊆ D, high A) := by
      obtain ⟨B,hB,hp⟩ := seed
      by_cases hb : q ∈ B
      · right
        refine ⟨B.erase q, ?_, by simpa [high,Finset.insert_erase hb] using hp⟩
        intro i hi
        exact (Finset.mem_insert.mp (hB (Finset.mem_erase.mp hi).2)).resolve_left
          (Finset.mem_erase.mp hi).1
      · left
        refine ⟨B,?_,hp⟩
        intro i hi
        exact (Finset.mem_insert.mp (hB hi)).resolve_left (fun e => hb (e ▸ hi))
    have fullCount (r : Finset I → Prop) (h : ∀ A ⊆ D, r A) : countOn D r = 2^D.card := by
      unfold countOn
      rw [Finset.filter_true_of_mem (fun A hA => h A (Finset.mem_powerset.mp hA)),
        Finset.card_powerset]
    rw [Finset.card_insert_of_notMem hq, pow_succ, countOn_insert D hq]
    change 2 ^ D.card * 2 ≤ 2 * (countOn D p + countOn D high)
    by_cases h0 : ∃ A ⊆ D, p A
    · by_cases h1 : ∃ A ⊆ D, high A
      · have a := ih p h0 c0
        have b := ih high h1 c1
        omega
      · have full := closed_full D p h0 (by
          intro A hA hp i hi
          by_contra hb
          have nq : q ∉ A := fun h => hq (hA h)
          have miss : ¬p (toggle A q) := by
            simpa [toggle,nq,high] using (show ¬high A from fun h => h1 ⟨A,hA,h⟩)
          exact ne i hi (cap A (sub A hA) hp i (Finset.mem_insert_of_mem hi) q
            (Finset.mem_insert_self _ _) hb miss))
        rw [fullCount _ full]
        omega
    · have h1 := seeds.resolve_left h0
      have full := closed_full D high h1 (by
        intro A hA hp i hi
        by_contra hb
        have nq : q ∉ A := fun h => hq (hA h)
        have miss : ¬p (toggle (insert q A) q) := by
          simpa [toggle,nq] using (show ¬p A from fun h => h0 ⟨A,hA,h⟩)
        apply ne i hi
        apply cap (insert q A) (Finset.insert_subset_insert _ hA) hp i
          (Finset.mem_insert_of_mem hi) q (Finset.mem_insert_self _ _) _ miss
        simpa only [toggle_insert_other A (ne i hi)] using hb)
      rw [fullCount _ full]
      omega

-- At a false base with two true singleton neighbors, use a maximal set D
-- of free coordinates preserving both true sheets. Every exterior k
-- spoils at least half of one sheet by half_density. Each true vertex
-- has already spent its base edge, so both sheets together spend ≤10.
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

end SaturatedBase



end Problem
