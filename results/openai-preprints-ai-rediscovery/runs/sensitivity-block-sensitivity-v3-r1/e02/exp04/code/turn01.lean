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

open scoped BigOperators

namespace Sep

variable {T I : Type} [Fintype T] [DecidableEq I]

theorem row_budget (pos : T → Finset I)
    (hd : ∀ ⦃a b : T⦄, a ≠ b → Disjoint (pos a) (pos b))
    (D : Finset I) :
    (∑ b, (D ∩ pos b).card) ≤ D.card := by
  classical
  calc
    (∑ b, (D ∩ pos b).card) =
        (Finset.univ.biUnion fun b => D ∩ pos b).card := by
      symm
      apply Finset.card_biUnion
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact Finset.disjoint_left.mp (hd hab)
        (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
    _ ≤ D.card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_inter.mp hb).1

theorem neg_budget (pos neg : T → Finset I)
    (hd : ∀ ⦃a b : T⦄, a ≠ b → Disjoint (pos a) (pos b))
    (hsep : ∀ ⦃a b : T⦄, a ≠ b →
      3 ≤ (neg a ∩ pos b).card + (neg b ∩ pos a).card) :
    Fintype.card T * (3 * (Fintype.card T - 1)) ≤
      2 * ∑ a, (neg a).card := by
  classical
  let c : T → T → ℕ := fun a b => (neg a ∩ pos b).card
  have lower (a : T) : 3 * (Fintype.card T - 1) ≤ ∑ b, (c a b + c b a) := by
    calc
      _ = ∑ _b ∈ Finset.univ.erase a, (3 : ℕ) := by
        simp [Finset.card_erase_of_mem, Nat.mul_comm]
      _ ≤ ∑ b ∈ Finset.univ.erase a, (c a b + c b a) := by
        apply Finset.sum_le_sum
        intro b hb
        exact hsep (Finset.mem_erase.mp hb).1.symm
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intros
        exact Nat.zero_le _
  have upper : (∑ a, ∑ b, c a b) ≤ ∑ a, (neg a).card :=
    Finset.sum_le_sum fun a _ => row_budget pos hd (neg a)
  have swap : (∑ a, ∑ b, c b a) = ∑ b, ∑ a, c b a := Finset.sum_comm
  calc
    _ = ∑ _a : T, 3 * (Fintype.card T - 1) := by simp
    _ ≤ ∑ a, ∑ b, (c a b + c b a) := Finset.sum_le_sum fun a _ => lower a
    _ = (∑ a, ∑ b, c a b) + (∑ b, ∑ a, c b a) := by
      simp only [Finset.sum_add_distrib]
      rw [swap]
    _ ≤ (∑ a, (neg a).card) + (∑ a, (neg a).card) := Nat.add_le_add upper upper
    _ = _ := by omega

end Sep



end Problem
