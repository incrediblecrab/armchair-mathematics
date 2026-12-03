```lean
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
```
