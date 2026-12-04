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

namespace FractionalSeed

def comp {I K : Type} (g : (I → Bool) → Bool) (f : (K → Bool) → Bool)
    (x : I × K → Bool) : Bool := g (fun i => f (fun k => x (i,k)))

noncomputable def dirs {I : Type} [Fintype I] (g : (I → Bool) → Bool)
    (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

def Budget {I : Type} [Fintype I] (g : (I → Bool) → Bool)
    (w : Bool → ℝ) (L : ℝ) : Prop :=
  ∀ x, (∑ i ∈ dirs g x, w (x i)) ≤ L * w (g x)

theorem comp_active {I K : Type} (g : (I → Bool) → Bool)
    (f : (K → Bool) → Bool) (x : I × K → Bool) (i : I) (k : K) :
    comp g f (flip x {(i,k)}) ≠ comp g f x ↔
      g (flip (fun j => f (fun a => x (j,a))) {i}) ≠ comp g f x ∧
      f (flip (fun a => x (i,a)) {k}) ≠ f (fun a => x (i,a)) := by
  classical
  let row (j : I) := fun a : K => x (j,a)
  let y (j : I) := f (row j)
  let z (j : I) := f (fun a => flip x {(i,k)} (j,a))
  have hr : (fun a => flip x {(i,k)} (i,a)) = flip (row i) {k} := by
    funext a
    by_cases ha : a = k
    · subst a
      simp [flip, row]
    · simp [flip, row, ha]
  have ho (j : I) (hj : j ≠ i) : (fun a => flip x {(i,k)} (j,a)) = row j := by
    funext a
    simp [flip, row, hj]
  change g z ≠ g y ↔ g (flip y {i}) ≠ g y ∧ f (flip (row i) {k}) ≠ f (row i)
  by_cases h : f (flip (row i) {k}) = f (row i)
  · have hz : z = y := by
      funext j
      by_cases hj : j = i
      · subst j
        exact (congrArg f hr).trans h
      · exact congrArg f (ho j hj)
    simp [hz, h]
  · have neg_of_ne (a b : Bool) (hab : a ≠ b) : a = !b := by
      cases a <;> cases b <;> simp_all
    have hz : z = flip y {i} := by
      funext j
      by_cases hj : j = i
      · subst j
        calc
          z i = f (flip (row i) {k}) := congrArg f hr
          _ = !(y i) := neg_of_ne _ _ h
          _ = flip y {i} i := by simp [flip]
      · calc
          z j = y j := congrArg f (ho j hj)
          _ = flip y {i} j := by simp [flip, hj]
    simp [hz, h]

theorem comp_count {I K : Type} [Fintype I] [Fintype K]
    (g : (I → Bool) → Bool) (f : (K → Bool) → Bool) (x : I × K → Bool) :
    sensitivityAt (comp g f) x =
      ∑ i ∈ dirs g (fun j => f (fun a => x (j,a))), sensitivityAt f (fun a => x (i,a)) := by
  classical
  let row (i : I) := fun a : K => x (i,a)
  let y (i : I) := f (row i)
  have he (i : I) (k : K) :
      comp g f (flip x {(i,k)}) ≠ comp g f x ↔
        g (flip y {i}) ≠ g y ∧ f (flip (row i) {k}) ≠ f (row i) :=
    comp_active g f x i k
  change sensitivityAt (comp g f) x = ∑ i ∈ dirs g y, sensitivityAt f (row i)
  simp only [sensitivityAt, dirs, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : g (flip y {i}) ≠ g y
  · simp [he, h]
  · simp [he, h]

theorem bound_step {I K : Type} [Fintype I] [Fintype K]
    {g : (I → Bool) → Bool} {f : (K → Bool) → Bool}
    {w : Bool → ℝ} {M L : ℝ} (hM : 0 ≤ M) (hg : Budget g w L)
    (hf : ∀ a, (sensitivityAt f a : ℝ) ≤ M * w (f a)) (x : I × K → Bool) :
    (sensitivityAt (comp g f) x : ℝ) ≤ (M * L) * w (comp g f x) := by
  classical
  let row (i : I) := fun k : K => x (i,k)
  let y (i : I) := f (row i)
  calc
    (sensitivityAt (comp g f) x : ℝ) =
        ∑ i ∈ dirs g y, (sensitivityAt f (row i) : ℝ) := by
          rw [comp_count, Nat.cast_sum]
    _ ≤ ∑ i ∈ dirs g y, M * w (y i) := Finset.sum_le_sum fun i _ => hf (row i)
    _ = M * ∑ i ∈ dirs g y, w (y i) := (Finset.mul_sum ..).symm
    _ ≤ M * (L * w (g y)) := mul_le_mul_of_nonneg_left (hg y) hM
    _ = (M * L) * w (comp g f x) := (mul_assoc ..).symm

end FractionalSeed



end Problem
