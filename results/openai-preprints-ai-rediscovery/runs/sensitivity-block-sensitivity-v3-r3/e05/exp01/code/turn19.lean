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

namespace WidthSchedule

noncomputable def paint {I J : Type} (x : I × J → Bool) (T : Finset I)
    (r : J → Bool) (z : I × J) : Bool := if z.1 ∈ T then r z.2 else x z

def Hop {I J : Type} (F : (I × J → Bool) → ℝ) (S : ℝ) : Prop :=
  ∀ (x : I × J → Bool) (a : I) (j : J) (E : Finset I),
    (∀ i ∈ E, ∀ k, x (a,k) = x (i,k)) →
    (E.card : ℝ) * |F (flip x {(a,j)}) - F x| ≤ S

theorem batch {I J : Type} (F : (I × J → Bool) → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hop : Hop F S) (q : ℕ) (x : I × J → Bool) (E T : Finset I)
    (r : J → Bool) (j : J) (rows : ∀ i ∈ E, ∀ k, x (i,k) = r k)
    (sub : T ⊆ E) (big : (q+1)*T.card ≤ E.card) :
    (q : ℝ) * |F (paint x T (flip r {j})) - F x| ≤ S := by
  classical
  let X (U : Finset I) := paint x U (flip r {j})
  let n := q * T.card
  have step (U : Finset I) (hU : U ⊆ T) (a : I) (ha : a ∈ T) (hn : a ∉ U) :
      (n : ℝ) * |F (X (insert a U)) - F (X U)| ≤ S := by
    have e : flip (X U) {(a,j)} = X (insert a U) := by
      funext ⟨b,k⟩
      by_cases h : b = a
      · subst b
        simp [X, paint, flip, hn, rows a (sub ha)]
      · simp [X, paint, flip, h]
    have localCost := hop (X U) a j (E \ U) (fun i hi k => by
      obtain ⟨hei,hni⟩ := Finset.mem_sdiff.mp hi
      simp [X, paint, hn, hni, rows a (sub ha), rows i hei])
    rw [e] at localCost
    have size : n ≤ (E \ U).card := by
      rw [Finset.card_sdiff_of_subset (hU.trans sub)]
      have hc := Finset.card_le_card hU
      have hb := big
      rw [Nat.add_mul, Nat.one_mul] at hb
      dsimp [n]
      omega
    exact (mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ (E \ U).card by exact_mod_cast size)
      (abs_nonneg _)).trans localCost
  have loop (U : Finset I) : U ⊆ T →
      (n : ℝ) * |F (X U) - F x| ≤ (U.card : ℝ) * S := by
    induction U using Finset.induction_on with
    | empty =>
      intro _
      have e : X ∅ = x := by funext z; simp [X, paint]
      simp [e]
    | @insert a U hn ih =>
      intro h
      obtain ⟨ha,hU⟩ := Finset.insert_subset_iff.mp h
      have tri := mul_le_mul_of_nonneg_left
        (abs_sub_le (F (X (insert a U))) (F (X U)) (F x)) (Nat.cast_nonneg (α := ℝ) n)
      rw [mul_add] at tri
      rw [Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [step U hU a ha hn, ih hU]
  by_cases he : T.card = 0
  · have et := Finset.card_eq_zero.mp he
    simpa [et, paint] using hS
  · have h := loop T (by rfl)
    dsimp only [n, X] at h
    rw [Nat.cast_mul] at h
    have hp : (0 : ℝ) < T.card := by exact_mod_cast Nat.pos_of_ne_zero he
    by_contra! bad
    have stricter := mul_lt_mul_of_pos_left bad hp
    nlinarith only [stricter, h]

theorem nested_completion {I J : Type} (F : (I × J → Bool) → ℝ) (S : ℝ)
    (hS : 0 ≤ S) (hop : Hop F S) (q : ℕ) (js : List J)
    (x : I × J → Bool) (E : Finset I) (a : I) (ha : a ∈ E) (r : J → Bool)
    (rows : ∀ i ∈ E, ∀ k, x (i,k) = r k) (big : (q+1)^js.length ≤ E.card) :
    (q : ℝ) * |F (paint x {a} (js.foldl (fun w j => flip w {j}) r)) - F x| ≤
      2 * (js.length : ℝ) * S := by
  classical
  induction js generalizing x E r with
  | nil =>
    have e : paint x {a} r = x := by
      funext ⟨i,k⟩
      by_cases h : i = a
      · subst i
        simp [paint, rows a ha]
      · simp [paint, h]
    simp [e]
  | cons j js ih =>
    let k := (q+1)^js.length
    have hk : 0 < k := by dsimp [k]; positivity
    have hb : (q+1)*k ≤ E.card := by
      simpa only [k, List.length_cons, pow_succ, Nat.mul_comm] using big
    have hkE : k ≤ E.card := by
      have hh := hb
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
    have hc : k-1 ≤ (E.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨U,hU,uc⟩ : ∃ U ⊆ E.erase a, U.card = k-1 := Finset.exists_subset_card_eq hc
    have hn : a ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
    let T := insert a U
    have tc : T.card = k := by
      change (insert a U).card = k
      rw [Finset.card_insert_of_notMem hn]
      omega
    have sub : T ⊆ E :=
      Finset.insert_subset_iff.mpr ⟨ha, hU.trans (Finset.erase_subset _ _)⟩
    let r' := flip r {j}
    let v := js.foldl (fun w i => flip w {i}) r'
    let X := paint x T r'
    let y := paint x {a} v
    let Y := paint y U r'
    have front : (q : ℝ) * |F X - F x| ≤ S :=
      batch F S hS hop q x E T r j rows sub (by rwa [tc])
    have remSize : (q+1)*U.card ≤ (E.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      have hEq : k = U.card + 1 := by omega
      have hh := hb
      rw [hEq, Nat.mul_add, Nat.mul_one] at hh
      omega
    have back : (q : ℝ) * |F Y - F y| ≤ S :=
      batch F S hS hop q y (E.erase a) U r j (fun i hi z => by
        obtain ⟨hi',hiE⟩ := Finset.mem_erase.mp hi
        simpa [y, paint, hi'] using rows i hiE z) hU remSize
    have e : paint X {a} v = Y := by
      funext ⟨i,z⟩
      by_cases h : i = a
      · subst i
        simp [X, Y, y, paint, hn]
      · simp [X, Y, y, paint, T, h]
    have mid : (q : ℝ) * |F Y - F X| ≤ 2 * (js.length : ℝ) * S := by
      rw [← e]
      apply ih (x := X) (E := T) (r := r')
      · exact Finset.mem_insert_self _ _
      · intro i hi z
        simp [X, paint, hi]
      · exact tc.ge
    have tri : |F y - F x| ≤ |F y - F Y| + |F Y - F X| + |F X - F x| := by
      calc
        _ ≤ |F y - F X| + |F X - F x| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add_right (abs_sub_le _ _ _) _
    rw [abs_sub_comm (F Y) (F y)] at back
    have hh := mul_le_mul_of_nonneg_left tri (Nat.cast_nonneg (α := ℝ) q)
    rw [mul_add, mul_add] at hh
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    change (q : ℝ) * |F y - F x| ≤ 2 * ((js.length : ℝ) + 1) * S
    nlinarith only [front, back, mid, hh]

end WidthSchedule



end Problem
