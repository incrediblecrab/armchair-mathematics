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


private theorem undo_inside {I : Type} (x : I → Bool) (B : Finset I)
    {i : I} (hi : i ∈ B) : flip (flip x B) {i} = flip x (B.erase i) := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, Finset.mem_erase, hj]

private theorem narrow_block {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (B : Finset I) (h : f (flip x B) ≠ f x) :
    ∃ A ⊆ B, A.Nonempty ∧ f (flip x A) ≠ f x ∧ A.card ≤ sensitivity f := by
  classical
  induction B using Finset.strongInductionOn with
  | H B ih =>
    by_cases hs : ∃ i ∈ B, f (flip x (B.erase i)) ≠ f x
    · obtain ⟨i, hi, he⟩ := hs
      obtain ⟨A, hA, hn, hf, hc⟩ := ih (B.erase i) (Finset.erase_ssubset hi) he
      exact ⟨A, hA.trans (Finset.erase_subset _ _), hn, hf, hc⟩
    · refine ⟨B, Finset.Subset.rfl, ?_, h, ?_⟩
      · apply Finset.nonempty_iff_ne_empty.mpr
        rintro rfl
        exact h (by simp [flip])
      · calc
          B.card ≤ sensitivityAt f (flip x B) := by
            apply Finset.card_le_card
            intro i hi
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [undo_inside x B hi]
            have he : f (flip x (B.erase i)) = f x := by
              by_contra hn
              exact hs ⟨i, hi, hn⟩
            exact he ▸ h.symm
          _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

private noncomputable def wireInput {I J : Type} (p : I → Option J)
    (x : I → Bool) (y : J → Bool) : I → Bool := fun a =>
  match p a with
  | none => x a
  | some b => if y b then !(x a) else x a

private theorem wire_sensitivityAt {I J : Type} [Fintype I] [Fintype J]
    (p : I → Option J) (hp : ∀ a b j, p a = some j → p b = some j → a = b)
    (x : I → Bool) (f : (I → Bool) → Bool) (label : Bool → Bool) (y : J → Bool) :
    sensitivityAt (fun z => label (f (wireInput p x z))) y ≤
      sensitivityAt f (wireInput p x y) := by
  classical
  let S := Finset.univ.filter fun j => label (f (wireInput p x (flip y {j}))) ≠
    label (f (wireInput p x y))
  let T := Finset.univ.filter fun i => f (flip (wireInput p x y) {i}) ≠ f (wireInput p x y)
  change S.card ≤ T.card
  calc
    S.card = (S.image some).card :=
      (Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)).symm
    _ ≤ (T.image p).card := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hn : f (wireInput p x (flip y {j})) ≠ f (wireInput p x y) :=
        fun he => (Finset.mem_filter.mp hj).2 (congrArg label he)
      have ha (a : I) : wireInput p x (flip y {j}) a =
          if p a = some j then !(wireInput p x y a) else wireInput p x y a := by
        cases hv : p a with
        | none => simp [wireInput, hv]
        | some b =>
          by_cases hb : b = j
          · subst b
            cases hy : y j <;> simp [wireInput, hv, flip, hy]
          · simp [wireInput, hv, flip, hb]
      by_cases hx : ∃ i, p i = some j
      · obtain ⟨i, hi⟩ := hx
        have he : wireInput p x (flip y {j}) = flip (wireInput p x y) {i} := by
          funext a
          rw [ha]
          by_cases h : a = i
          · subst a; simp [hi, flip]
          · have hp' : p a ≠ some j := fun h' => h (hp a i j h' hi)
            simp [hp', flip, h]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, he ▸ hn⟩, hi⟩
      · exact False.elim (hn (congrArg f (funext fun a => by
          rw [ha, if_neg (fun h => hx ⟨a, h⟩)])))
    _ ≤ T.card := Finset.card_image_le

#check Finset.exists_mem_eq_sup
#check Finset.exists_mem_eq_sup'
#check Finset.le_sup
#check Finset.sup_le
#check Fintype.equivFin
#check Fin.castLEEmb
#check Fintype.card_coe
#check Finset.card_image_of_injective
#check Finset.disjoint_left
#check Finset.disjoint_of_subset
#check Finset.card_fin
#check Finset.univ_nonempty



end Problem
