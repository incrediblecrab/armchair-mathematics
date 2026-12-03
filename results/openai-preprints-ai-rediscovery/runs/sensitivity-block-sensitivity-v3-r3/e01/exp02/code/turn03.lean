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


open scoped BigOperators

private def pairD (a b : Bool) : ℕ := if a ≠ b then 1 else 0

private theorem pairTri (a b c : Bool) :
    pairD a c ≤ pairD a b + pairD b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem pairStar {I J : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (A : Finset J) (g : J ↪ I) :
    (∑ j ∈ A, pairD (f x) (f (flip x {g j}))) ≤ sensitivity f := by
  classical
  let B := A.filter (fun j => f x ≠ f (flip x {g j}))
  calc
    _ = B.card := by simp only [B, pairD, Finset.card_filter]
    _ = (B.image g).card := (Finset.card_image_of_injective B g.injective).symm
    _ ≤ sensitivityAt f x := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.symm⟩
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

private noncomputable def pairSwitch {J : Type} [DecidableEq J] (i j : J) :
    Equiv.Perm (Equiv.Perm J) where
  toFun π := (Equiv.swap i j).trans π
  invFun π := (Equiv.swap i j).trans π
  left_inv π := by ext a; change π (Equiv.swap i j (Equiv.swap i j a)) = π a; simp
  right_inv π := by ext a; change π (Equiv.swap i j (Equiv.swap i j a)) = π a; simp

private theorem pairAverage {J : Type} [Fintype J] [DecidableEq J]
    (i : J) (U : Finset J) (e : Equiv.Perm J → ℕ) (s : ℕ)
    (h : ∀ π, (∑ j ∈ U, e (pairSwitch i j π)) ≤ s) :
    U.card * (∑ π, e π) ≤ Fintype.card (Equiv.Perm J) * s := by
  classical
  calc
    _ = ∑ _j ∈ U, ∑ π, e π := by simp
    _ = ∑ j ∈ U, ∑ π, e (pairSwitch i j π) :=
      Finset.sum_congr rfl fun j _ => ((pairSwitch i j).sum_comp e).symm
    _ = ∑ π, ∑ j ∈ U, e (pairSwitch i j π) := Finset.sum_comm
    _ ≤ ∑ _π : Equiv.Perm J, s := Finset.sum_le_sum fun π _ => h π
    _ = _ := by simp

private theorem pairAdd {I : Type} [DecidableEq I] (x : I → Bool)
    (A : Finset I) (a : I) (ha : a ∉ A) :
    flip x (insert a A) = flip (flip x A) {a} := by
  classical
  funext b
  by_cases h : b = a
  · subst b; simp [flip, ha]
  · simp [flip, h]

private noncomputable def pairV {J I : Type} [DecidableEq I]
    (g : J ↪ I) (base : Equiv.Perm J → I → Bool)
    (T : Finset J) (π : Equiv.Perm J) : I → Bool :=
  flip (base π) (T.image (fun a => g (π a)))

private theorem pairWalk {J I : Type} [Fintype J] [Fintype I]
    [DecidableEq J] [DecidableEq I]
    (f : (I → Bool) → Bool) (g : J ↪ I) (base : Equiv.Perm J → I → Bool)
    (S U : Finset J) (hu : ∀ j ∈ U, j ∉ S)
    (hb : ∀ i ∈ S, ∀ j ∈ U, ∀ π, base (pairSwitch i j π) = base π)
    (T : Finset J) (ht : T ⊆ S) :
    U.card * (∑ π, pairD (f (base π)) (f (pairV g base T π))) ≤
      T.card * (Fintype.card (Equiv.Perm J) * sensitivity f) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [pairV, flip, pairD]
  | @insert i T hi ih =>
    have hiS : i ∈ S := ht (Finset.mem_insert_self i T)
    have hTS : T ⊆ S := fun _ ha => ht (Finset.mem_insert_of_mem ha)
    let e := fun π => pairD (f (pairV g base T π)) (f (pairV g base (insert i T) π))
    have he := pairAverage i U e (sensitivity f) (by
      intro π
      calc
        _ = ∑ j ∈ U, pairD (f (pairV g base T π))
                (f (flip (pairV g base T π) {g (π j)})) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjT : j ∉ T := fun ha => hu j hj (hTS ha)
          have him : T.image (fun a => g ((pairSwitch i j π) a)) =
                     T.image (fun a => g (π a)) := by
            apply Finset.image_congr
            intro a ha
            have hai : a ≠ i := fun q => hi (q ▸ ha)
            have haj : a ≠ j := fun q => hjT (q ▸ ha)
            change g (π (Equiv.swap i j a)) = g (π a)
            rw [Equiv.swap_apply_of_ne_of_ne hai haj]
          have hn : g (π j) ∉ T.image (fun a => g (π a)) := by
            intro hm
            obtain ⟨a, ha, q⟩ := Finset.mem_image.mp hm
            exact hjT ((π.injective (g.injective q)) ▸ ha)
          have hsj : (pairSwitch i j π) i = π j := by
            change π (Equiv.swap i j i) = π j
            simp
          dsimp only [e, pairV]
          rw [hb i hiS j hj π, Finset.image_insert, him, hsj, pairAdd _ _ _ hn]
        _ ≤ _ := pairStar f (pairV g base T π) U (π.toEmbedding.trans g))
    have htri := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm J)))
      (fun π _ => pairTri (f (base π)) (f (pairV g base T π))
        (f (pairV g base (insert i T) π)))
    rw [Finset.sum_add_distrib] at htri
    calc
      _ ≤ U.card * ((∑ π, pairD (f (base π)) (f (pairV g base T π))) + ∑ π, e π) :=
        Nat.mul_le_mul_left _ htri
      _ ≤ _ := by
        rw [Nat.mul_add, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
        exact Nat.add_le_add (ih hTS) he

#check Finset.exists_subset_card_eq
#check Finset.card_compl
#check Finset.sum_erase_add
#check Equiv.swap_apply_of_ne_of_ne
#check Nat.le_of_mul_le_mul_left
#check Finset.card_erase_of_mem



end Problem
