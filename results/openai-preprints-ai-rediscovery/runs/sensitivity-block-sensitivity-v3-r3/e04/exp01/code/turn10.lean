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

namespace WeightedCap

variable {I : Type} [Fintype I] [DecidableEq I]

def up (f : Finset I → Bool) (A : Finset I) : Finset I :=
  (Finset.univ \ A).filter fun i => f (insert i A) ≠ f A

def dn (f : Finset I → Bool) (A : Finset I) : Finset I :=
  A.filter fun i => f (A.erase i) ≠ f A

def Cap (f : Finset I → Bool) (K r : ℝ) : Prop :=
  ∀ A, ((up f A).card : ℝ) + r * ((dn f A).card : ℝ) <
    K * (if f A then r else 1)

def NoPeak (f : Finset I → Bool) : Prop :=
  ∀ (A : Finset I) (i j : I), f A = false → f (insert i A) = true →
    f (insert j (insert i A)) = true

theorem noPeak_of_low {f : Finset I → Bool} {K r : ℝ}
    (cap : Cap f K r) (hr : 0 ≤ r) (low : K*r ≤ 1+r) : NoPeak f := by
  intro A i j hA hi
  cases hj : f (insert j (insert i A)) with
  | true => rfl
  | false =>
    have ni : i ∉ A := by
      intro h
      rw [Finset.insert_eq_of_mem h, hA] at hi
      contradiction
    have nj : j ∉ insert i A := by
      intro h
      rw [Finset.insert_eq_of_mem h, hi] at hj
      contradiction
    have hu : j ∈ up f (insert i A) := by simp [up, nj, hi, hj]
    have hd : i ∈ dn f (insert i A) := by simp [dn, ni, hi, hA]
    have u : (1:ℝ) ≤ ((up f (insert i A)).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨_,hu⟩ : 0 < (up f (insert i A)).card)
    have d : (1:ℝ) ≤ ((dn f (insert i A)).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨_,hd⟩ : 0 < (dn f (insert i A)).card)
    have hc := cap (insert i A)
    simp only [hi, ite_true, Bool.true_eq_true] at hc
    nlinarith [mul_le_mul_of_nonneg_left d hr]

theorem extend_true {f : Finset I → Bool} (h : NoPeak f)
    (T S : Finset I) (i : I) (hs : f (insert i S) = true)
    (hz : ∀ A ⊆ T ∪ S, f A = false) : f (insert i (T ∪ S)) = true := by
  induction T using Finset.induction_on with
  | empty => simpa using hs
  | @insert j T hj ih =>
    have sub : T ∪ S ⊆ insert j T ∪ S := by
      rw [Finset.insert_union]
      exact Finset.subset_insert ..
    have step := h (T ∪ S) i j (hz _ sub) (ih (fun A hA => hz _ (hA.trans sub)))
    rwa [Finset.insert_union, Finset.insert_comm i j] 

theorem extend_false {f : Finset I → Bool} (h : NoPeak f)
    {X : Finset I} {i : I} (hx : ∀ A ⊆ X, f A = false)
    (hi : f (insert i X) = false) :
    ∀ A ⊆ insert i X, f A = false := by
  intro A hA
  have sub : A.erase i ⊆ X := by
    intro j hj
    exact (Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hj))).resolve_left
      (Finset.ne_of_mem_erase hj)
  by_cases hm : i ∈ A
  · cases e : f A with
    | false => rfl
    | true =>
      have ep : f (insert i (A.erase i)) = true := by simpa [Finset.insert_erase hm] using e
      have hh := extend_true h X (A.erase i) i ep (by
        rw [Finset.union_eq_left.mpr sub]
        exact hx)
      rw [Finset.union_eq_left.mpr sub, hi] at hh
      contradiction
  · exact hx _ (fun j hj => (Finset.mem_insert.mp (hA hj)).resolve_left
      (fun he => hm (he ▸ hj)))

theorem low_block_bound {f : Finset I → Bool} {K r : ℝ}
    (cap : Cap f K r) (hr : 0 ≤ r) (low : K*r ≤ 1+r) (h0 : f ∅ = false)
    {m : ℕ} (B : Fin m → Finset I) (hon : ∀ t, f (B t) = true)
    (dis : ∀ t u, t ≠ u → Disjoint (B t) (B u)) : (m : ℝ) < K := by
  classical
  let cubes := Finset.univ.filter fun X : Finset I => ∀ A ⊆ X, f A = false
  have mem (X : Finset I) : X ∈ cubes ↔ ∀ A ⊆ X, f A = false := by simp [cubes]
  have ne : cubes.Nonempty := ⟨∅, (mem _).mpr (by simpa using h0)⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image cubes Finset.card ne
  have hx := (mem X).mp hX
  have fx := hx X (Finset.Subset.refl _)
  have ext (i : I) (h : i ∉ X) : i ∈ up f X := by
    cases e : f (insert i X) with
    | true => simp [up, h, fx, e]
    | false =>
      have hy := (mem _).mpr (extend_false (noPeak_of_low cap hr low) hx e)
      have hh := hmax (insert i X) hy
      rw [Finset.card_insert_of_notMem h] at hh
      omega
  have miss (t : Fin m) : ∃ i ∈ B t, i ∉ X := by
    by_contra! hh
    have := hx (B t) hh
    rw [hon] at this
    contradiction
  choose j hj hj' using miss
  let hit (t : Fin m) : ↥(up f X) := ⟨j t, ext _ (hj' t)⟩
  have inj : Function.Injective hit := by
    intro t u he
    by_contra hn
    have eq : j t = j u := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (dis t u hn) (hj t) (eq.symm ▸ hj u)
  have le : m ≤ (up f X).card := by simpa using Fintype.card_le_of_injective hit inj
  have hc := cap X
  simp [fx] at hc
  have le' : (m : ℝ) ≤ ((up f X).card : ℝ) := by exact_mod_cast le
  linarith [mul_nonneg hr (Nat.cast_nonneg (dn f X).card : (0:ℝ) ≤ _)]

end WeightedCap



end Problem
