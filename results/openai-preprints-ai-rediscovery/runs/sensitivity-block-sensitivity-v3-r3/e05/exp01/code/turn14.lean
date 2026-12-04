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

namespace WidthOrbit

def pull {I J : Type} (p : Equiv.Perm I) (x : I × J → Bool) (z : I × J) : Bool :=
  x (p z.1, z.2)

theorem pull_flip {I J : Type} (p : Equiv.Perm I) (x : I × J → Bool)
    (a : I) (j : J) :
    pull p (flip x {(a,j)}) = flip (pull p x) {(p.symm a,j)} := by
  classical
  funext ⟨i,k⟩
  have he : p i = a ↔ i = p.symm a := by
    constructor
    · intro h
      simpa using congrArg p.symm h
    · rintro rfl
      simp
  simp [pull, flip, he]

theorem same_hop {I J V : Type} (F : (I × J → Bool) → V)
    (inv : ∀ x p, F (pull p x) = F x) (x : I × J → Bool)
    (a b : I) (j : J) (h : ∀ k, x (a,k) = x (b,k)) :
    F (flip x {(a,j)}) = F (flip x {(b,j)}) := by
  classical
  let q := Equiv.swap a b
  have fixx : pull q x = x := by
    funext ⟨i,k⟩
    by_cases ha : i = a
    · subst i
      simpa [pull, q] using (h k).symm
    · by_cases hb : i = b
      · subst i
        simpa [pull, q] using h k
      · simp [pull, q, Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [← inv (flip x {(a,j)}) q, pull_flip, fixx]
  simp [q]

theorem count_edges {A H : Type} [Fintype A] (f : (A → Bool) → Bool)
    (x : A → Bool) (E : Finset H) (u : H → A) (inj : Function.Injective u)
    (hit : ∀ i ∈ E, f (flip x {u i}) ≠ f x) : E.card ≤ sensitivity f := by
  classical
  calc
    E.card ≤ sensitivityAt f x := by
      unfold sensitivityAt
      apply Finset.card_le_card_of_injOn u
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit i hi⟩
      · exact inj.injOn
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem symmetric_hop {I J : Type} [Fintype I] [Fintype J]
    (f : (I × J → Bool) → Bool) (inv : ∀ x p, f (pull p x) = f x)
    (x : I × J → Bool) (a : I) (j : J) (E : Finset I)
    (rows : ∀ i ∈ E, ∀ k, x (a,k) = x (i,k))
    (hit : f (flip x {(a,j)}) ≠ f x) : E.card ≤ sensitivity f := by
  apply count_edges f x E (fun i => (i,j)) (fun _ _ h => congrArg Prod.fst h)
  intro i hi
  rwa [← same_hop f inv x a i j (rows i hi)]

def mark (b : Bool) : ℝ := if b then 1 else 0

noncomputable def mass {I J : Type} [Fintype I] (f : (I × J → Bool) → Bool)
    (x : I × J → Bool) : ℝ := ∑ p : Equiv.Perm I, mark (f (pull p x))

theorem mass_pull {I J : Type} [Fintype I] (f : (I × J → Bool) → Bool)
    (x : I × J → Bool) (q : Equiv.Perm I) : mass f (pull q x) = mass f x := by
  classical
  let e : Equiv.Perm I ≃ Equiv.Perm I :=
    { toFun := fun p => p.trans q
      invFun := fun p => p.trans q.symm
      left_inv := fun p => by ext i; simp
      right_inv := fun p => by ext i; simp }
  exact e.sum_comp (fun p => mark (f (pull p x)))

theorem row_hop_budget {I J : Type} [Fintype I] [Fintype J]
    (f : (I × J → Bool) → Bool) (x : I × J → Bool) (a : I) (j : J)
    (E : Finset I) (hE : ∀ i ∈ E, ∀ k, x (a,k) = x (i,k)) :
    (E.card : ℝ) * |mass f (flip x {(a,j)}) - mass f x| ≤
      (Fintype.card (Equiv.Perm I) : ℝ) * sensitivity f := by
  classical
  let cost (i : I) (p : Equiv.Perm I) : ℝ :=
    |mark (f (pull p (flip x {(i,j)}))) - mark (f (pull p x))|
  have one (i : I) : |mass f (flip x {(i,j)}) - mass f x| ≤ ∑ p, cost i p := by
    unfold mass
    rw [← Finset.sum_sub_distrib]
    apply Finset.abs_sum_le_sum_abs
  have local_bound (p : Equiv.Perm I) : (∑ i ∈ E, cost i p) ≤ sensitivity f := by
    let y := pull p x
    let D := E.filter fun i => f (flip y {(p.symm i,j)}) ≠ f y
    have eqcost (i : I) : cost i p =
        if f (flip y {(p.symm i,j)}) ≠ f y then 1 else 0 := by
      dsimp [cost]
      rw [pull_flip]
      change |mark (f (flip y {(p.symm i,j)})) - mark (f y)| = _
      cases f (flip y {(p.symm i,j)}) <;> cases f y <;> norm_num [mark]
    have eqsum : (∑ i ∈ E, cost i p) = (D.card : ℝ) := by
      simp only [eqcost, D, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [eqsum]
    have hh := count_edges f y D (fun i => (p.symm i,j))
      (fun _ _ e => p.symm.injective (congrArg Prod.fst e))
      (fun i hi => (Finset.mem_filter.mp hi).2)
    exact_mod_cast hh
  calc
    _ = ∑ i ∈ E, |mass f (flip x {(i,j)}) - mass f x| := by
      rw [← Finset.sum_congr rfl (fun i hi =>
        congrArg (fun z : ℝ => |z - mass f x|)
          (same_hop (mass f) (mass_pull f) x a i j (hE i hi)))]
      simp
    _ ≤ ∑ i ∈ E, ∑ p, cost i p := Finset.sum_le_sum fun i _ => one i
    _ = ∑ p, ∑ i ∈ E, cost i p := Finset.sum_comm
    _ ≤ ∑ _p : Equiv.Perm I, (sensitivity f : ℝ) :=
      Finset.sum_le_sum fun p _ => local_bound p
    _ = _ := by simp

end WidthOrbit



end Problem
