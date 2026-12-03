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


open Finset
open scoped BigOperators

private def pwErr (a b : Bool) : ℕ := if a = b then 0 else 1

private theorem pwTri (a b c : Bool) :
    pwErr a c ≤ pwErr a b + pwErr b c := by
  cases a <;> cases b <;> cases c <;> decide

private def pwExchange {K J : Type} [DecidableEq K] (i : K) :
    ((K → J) × J) ≃ ((K → J) × J) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by
    rintro ⟨u,r⟩
    apply Prod.ext
    · funext j
      by_cases h : j = i <;> simp [Function.update, h]
    · simp
  right_inv := by
    rintro ⟨u,r⟩
    apply Prod.ext
    · funext j
      by_cases h : j = i <;> simp [Function.update, h]
    · simp

private theorem pwResample {K J : Type} [Fintype K] [Fintype J] [DecidableEq K]
    (i : K) (e : (K → J) → ℕ) (s : ℕ)
    (h : ∀ u : K → J, ∑ r : J, e (Function.update u i r) ≤ s) :
    Fintype.card J * (∑ u, e u) ≤ Fintype.card (K → J) * s := by
  classical
  calc
    _ = ∑ p : (K → J) × J, e p.1 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp [Nat.mul_comm]
    _ = ∑ p : (K → J) × J, e ((pwExchange i p).1) := by
      exact ((pwExchange (J := J) i).sum_comp (fun p => e p.1)).symm
    _ = ∑ u : K → J, ∑ r : J, e (Function.update u i r) := by
      rw [Fintype.sum_prod_type]; rfl
    _ ≤ ∑ _u : K → J, s := Finset.sum_le_sum fun u _ => h u
    _ = _ := by simp

private theorem pwWalk {K J : Type} [Fintype K] [Fintype J] [DecidableEq K]
    (c : Finset K → (K → J) → Bool) (s : ℕ)
    (step : ∀ (T : Finset K) (i : K), i ∉ T → ∀ u : K → J,
      ∑ r : J, pwErr (c T (Function.update u i r))
        (c (insert i T) (Function.update u i r)) ≤ s)
    (S : Finset K) :
    Fintype.card J * (∑ u, pwErr (c ∅ u) (c S u)) ≤
      S.card * (Fintype.card (K → J) * s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pwErr]
  | @insert i T hi ih =>
    have he := pwResample i (fun u => pwErr (c T u) (c (insert i T) u)) s
      (step T i hi)
    have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (K → J)))
      (fun u _ => pwTri (c ∅ u) (c T u) (c (insert i T) u))
    rw [Finset.sum_add_distrib] at ht
    calc
      _ ≤ Fintype.card J * ((∑ u, pwErr (c ∅ u) (c T u)) +
            ∑ u, pwErr (c T u) (c (insert i T) u)) := Nat.mul_le_mul_left _ ht
      _ ≤ _ := by
        rw [Nat.mul_add, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
        exact Nat.add_le_add ih he

#check Fintype.sum_prod_type
#check Function.update_of_ne
#check Finset.card_image_of_injective
#check Finset.sum_fiberwise_of_maps_to
#check Finset.sum_boole
#check Finset.sum_ite_irrel
#check Finset.card_filter
#check Finset.sum_le_sum_of_subset_of_nonneg
#check Finset.sum_fiberwise_eq_sum_filter
#check Equiv.sum_comp
#check Finset.sdiff_singleton_eq_erase
#check Finset.erase_insert_of_ne
#check Finset.prod_insert
#check Bool.xor_assoc



end Problem
