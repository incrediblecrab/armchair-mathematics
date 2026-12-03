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
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

-- from e02/library/l00
namespace Problem

noncomputable def orbitQueryCell {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) (c : Bool) :
    Finset ((I → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun g =>
    g x = c ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x

theorem orbitQuery_cutoff {I : Type} [Fintype I]
    (s : ℕ) (w : ((I → Bool) → Bool) → ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (budget : ∀ (x : I → Bool) (T : Finset I), T.card = s → ∀ c : Bool,
      (∑ g ∈ orbitQueryCell x T c,
        w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) ≤ 0) :
    ∀ f, 0 < w f → sensitivity f ≤ s := by
  classical
  intro f hf
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  by_contra! hbad
  let U : Finset I := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsize : s ≤ U.card := by
    change s ≤ sensitivityAt f x
    exact hbad.le
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem_cell (g : (I → Bool) → Bool) :
      g ∈ orbitQueryCell x T (f x) ↔
        g x = f x ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x := by
    simp only [orbitQueryCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfc : f ∈ orbitQueryCell x T (f x) := by
    refine (mem_cell f).mpr ⟨rfl, ?_⟩
    intro i hi
    have hu : i ∈ U := hTU hi
    exact (Finset.mem_filter.mp hu).2
  have hmin (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      s ≤ sensitivityAt g x := by
    rw [← hcard]
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cell g).mp hg).2 i hi⟩
  have hnon (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      0 ≤ w g * ((sensitivityAt g x : ℝ) - (s : ℝ)) := by
    apply mul_nonneg (hw g) (sub_nonneg.mpr ?_)
    exact_mod_cast hmin g hg
  have hpos : 0 < w f * ((sensitivityAt f x : ℝ) - (s : ℝ)) := by
    apply mul_pos hf (sub_pos.mpr ?_)
    exact_mod_cast hbad
  exact (not_lt_of_ge (budget x T hcard (f x)))
    (lt_of_lt_of_le hpos (Finset.single_le_sum hnon hfc))

end Problem

namespace FracPack

private def shiftBit (a b : Bool) : Bool := if a then !b else b

private theorem shiftBit_inj (a : Bool) : Function.Injective (shiftBit a) := by
  intro p q
  cases a <;> cases p <;> cases q <;> decide

private def moveBase {I : Type} (x z : I → Bool) : I → Bool :=
  fun i => shiftBit (x i) (z i)

private theorem move_zero {I : Type} (x : I → Bool) :
    moveBase x (fun _ => false) = x := by
  funext i
  cases h : x i <;> simp [moveBase,shiftBit,h]

private theorem move_flip {I : Type} (x z : I → Bool) (A : Finset I) :
    moveBase x (flip z A) = flip (moveBase x z) A := by
  classical
  funext i
  by_cases hi : i ∈ A <;> cases h : x i <;> simp [flip,moveBase,shiftBit,hi,h]

private theorem point_le_global {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : sensitivityAt f x ≤ sensitivity f := by
  classical
  unfold sensitivity
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

def UnitSeedBound : Prop :=
  ∀ (n : ℕ) (g : (Fin n → Bool) → Bool) (b : ℕ) (A : Fin b → Finset (Fin n)),
    g (fun _ => false) = false →
    (∀ j, g (flip (fun _ => false) (A j)) ≠ g (fun _ => false)) →
    (∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ 1) →
    b ≤ sensitivity g ^ 2

theorem unit_bound_of_seed_bound (H : UnitSeedBound) (n : ℕ)
    (f : (Fin n → Bool) → Bool) : blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  unfold blockSensitivity
  apply Finset.sup_le
  intro x _
  let g (z : Fin n → Bool) := shiftBit (f x) (f (moveBase x z))
  have base : g (fun _ => false) = false := by
    change shiftBit (f x) (f (moveBase x (fun _ => false))) = false
    rw [move_zero]
    cases f x <;> rfl
  have tr (z : Fin n → Bool) (D : Finset (Fin n)) :
      g (flip z D) ≠ g z ↔ f (flip (moveBase x z) D) ≠ f (moveBase x z) := by
    dsimp only [g]
    rw [move_flip]
    constructor
    · exact fun hn he => hn (congrArg _ he)
    · exact fun hn he => hn (shiftBit_inj _ he)
  have sg : sensitivity g ≤ sensitivity f := by
    unfold sensitivity at ⊢
    apply Finset.sup_le
    intro z _
    apply le_trans _ (point_le_global f (moveBase x z))
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (tr z {i}).mp (Finset.mem_filter.mp hi).2⟩
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro blocks _
  split
  next ok =>
    let e := (Fintype.equivFin ↥blocks).symm
    let A (j : Fin (Fintype.card ↥blocks)) := (e j).val
    have load (i : Fin n) : Fintype.card {j : Fin (Fintype.card ↥blocks) // i ∈ A j} ≤ 1 := by
      rw [Fintype.card_subtype]
      apply Finset.card_le_one.mpr
      intro j hj l hl
      by_contra hn
      have ne : (e j).val ≠ (e l).val :=
        fun he => hn (e.injective (Subtype.ext he))
      exact Finset.disjoint_left.mp (ok.1 _ (e j).property _ (e l).property ne)
        (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2
    have hits (j : Fin (Fintype.card ↥blocks)) :
        g (flip (fun _ => false) (A j)) ≠ g (fun _ => false) := by
      rw [tr,move_zero]
      exact (ok.2 _ (e j).property).2
    have h := (H n g _ A base hits load).trans (Nat.pow_le_pow_left sg 2)
    simpa only [Fintype.card_coe] using h
  next => exact Nat.zero_le _

theorem P_of_seed_bound (H : UnitSeedBound) : P := by
  refine ⟨1,fun n f => ?_⟩
  rw [one_mul]
  exact_mod_cast unit_bound_of_seed_bound H n f

theorem integral_seed_of_notP (h : ¬ P) :
    ∃ (n : ℕ) (g : (Fin n → Bool) → Bool) (b : ℕ) (A : Fin b → Finset (Fin n)),
      g (fun _ => false) = false ∧
      (∀ j, g (flip (fun _ => false) (A j)) ≠ g (fun _ => false)) ∧
      (∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ 1) ∧ sensitivity g ^ 2 < b := by
  classical
  have hn : ¬ UnitSeedBound := fun hb => h (P_of_seed_bound hb)
  unfold UnitSeedBound at hn
  push Not at hn
  exact hn

noncomputable def translateFamily {G : Type} [AddCommGroup G] [Fintype G]
    (S : Finset G) (j : Fin (Fintype.card G)) : Finset G := by
  classical
  exact Finset.univ.filter fun i => i - (Fintype.equivFin G).symm j ∈ S

theorem translate_load {G : Type} [AddCommGroup G] [Fintype G]
    (S : Finset G) (i : G) :
    Fintype.card {j : Fin (Fintype.card G) // i ∈ translateFamily S j} = S.card := by
  classical
  let e := (Fintype.equivFin G).symm
  have twice (z : G) : i - (i - z) = z := by abel
  have mem (j : Fin (Fintype.card G)) :
      i ∈ translateFamily S j ↔ i - e j ∈ S := by
    simp [translateFamily,e]
  let E : {j : Fin (Fintype.card G) // i ∈ translateFamily S j} ≃ ↥S :=
    { toFun := fun j => ⟨i - e j.val, (mem j.val).mp j.property⟩
      invFun := fun z => ⟨e.symm (i-z.val), (mem _).mpr (by
        rw [e.apply_symm_apply,twice]
        exact z.property)⟩
      left_inv := by
        intro j
        apply Subtype.ext
        change e.symm (i - (i - e j.val)) = j.val
        rw [twice,e.symm_apply_apply]
      right_inv := by
        intro z
        apply Subtype.ext
        change i - e (e.symm (i - z.val)) = z.val
        rw [e.apply_symm_apply,twice] }
  simpa only [Fintype.card_coe] using Fintype.card_congr E

end FracPack



end Problem
