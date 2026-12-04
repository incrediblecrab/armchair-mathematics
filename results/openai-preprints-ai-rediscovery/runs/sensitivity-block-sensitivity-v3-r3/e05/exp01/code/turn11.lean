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

namespace WidthNormalize

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def MinRow {I : Type} (f : (I → Bool) → Bool) (S : Finset I) : Prop :=
  ∀ T ⊆ S, f (bits T) = decide (T = S)

def trans {I : Type} (x y : I → Bool) (i : I) := if y i then !(x i) else x i

theorem trans_bits {I : Type} (x : I → Bool) (B : Finset I) :
    trans x (bits B) = flip x B := by
  classical
  funext i
  by_cases h : i ∈ B <;> simp [trans, bits, flip, h]

theorem trans_step {I : Type} (x y : I → Bool) (i : I) :
    trans x (flip y {i}) = flip (trans x y) {i} := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    cases e : y i <;> simp [trans, flip, e]
  · simp [trans, flip, h]

def norm {I : Type} (f : (I → Bool) → Bool) (x y : I → Bool) :=
  decide (f (trans x y) ≠ f x)

theorem norm_sens {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivity (norm f x) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro y _
  apply le_trans _ (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (trans x y)))
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_, hn⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro he
  apply hn
  simp [norm, trans_step, he]

theorem shrink {I : Type} (g : (I → Bool) → Bool) (gz : g (bits ∅) = false)
    (B : Finset I) (hb : g (bits B) = true) :
    ∃ A ⊆ B, A.Nonempty ∧ MinRow g A := by
  classical
  let good := B.powerset.filter fun A => g (bits A) = true
  have hB : B ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), hb⟩
  obtain ⟨A, ha, hmin⟩ := Finset.exists_min_image good Finset.card ⟨B,hB⟩
  obtain ⟨hs,ht⟩ := Finset.mem_filter.mp ha
  have hsub := Finset.mem_powerset.mp hs
  refine ⟨A,hsub, ?_, ?_⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [gz] at ht
  · intro T hT
    by_cases e : T = A
    · simpa [e] using ht
    · simp [e]
      cases he : g (bits T) with
      | false => rfl
      | true =>
        have hm := hmin T (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hT.trans hsub), he⟩)
        have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT,e⟩)
        omega

theorem square_of_normalized
    (square : ∀ {I : Type} [Fintype I] {b : ℕ} (g : (I → Bool) → Bool)
        (B : Fin b → Finset I), g (bits ∅) = false →
        (∀ i, (B i).Nonempty) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
        (∀ i, MinRow g (B i)) → b ≤ sensitivity g ^ 2)
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro blocks _
  split_ifs with h
  · let e : Fin blocks.card ≃ ↥blocks := (Fintype.equivFinOfCardEq (by simp)).symm
    let g := norm f x
    have gz : g (bits ∅) = false := by
      have hh : trans x (bits ∅) = x := by funext i; simp [trans, bits]
      simp [g,norm,hh]
    have hall (i : Fin blocks.card) : ∃ A ⊆ (e i).val, A.Nonempty ∧ MinRow g A := by
      apply shrink g gz
      simpa [g,norm,trans_bits] using (h.2 _ (e i).property).2
    choose A hA hn hm using hall
    have hd (i j : Fin blocks.card) (hij : i ≠ j) : Disjoint (A i) (A j) := by
      apply Disjoint.mono (hA i) (hA j)
      apply h.1 _ (e i).property _ (e j).property
      exact fun he => hij (e.injective (Subtype.ext he))
    exact (square g A gz hn hd hm).trans (Nat.pow_le_pow_left (norm_sens f x) 2)
  · exact Nat.zero_le _

end WidthNormalize



end Problem
