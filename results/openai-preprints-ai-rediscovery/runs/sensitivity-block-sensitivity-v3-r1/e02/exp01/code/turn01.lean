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

namespace PS

noncomputable section

variable {I : Type} [Fintype I]

def dirs (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

def apart (H : Finset (Finset I)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ≠ B → Disjoint A B

def pack (f : (I → Bool) → Bool) (x : I → Bool) (H : Finset (Finset I)) : Prop :=
  apart H ∧ ∀ A ∈ H, A.Nonempty ∧ f (flip x A) ≠ f x

def deletions (f : (I → Bool) → Bool) (x : I → Bool) (A : Finset I) : Prop :=
  ∀ i ∈ A, f (flip x (A.erase i)) = f x

def outside (f : (I → Bool) → Bool) (x : I → Bool) (A : Finset I) : Finset I :=
  dirs f (flip x A) \ A

theorem flip_comm_one (x : I → Bool) (A : Finset I) (i : I) :
    flip (flip x {i}) A = flip (flip x A) {i} := by
  funext j
  by_cases h : j = i <;> by_cases k : j ∈ A <;> simp [flip, h, k]

theorem flip_erase_one (x : I → Bool) {A : Finset I} {i : I} (hi : i ∈ A) :
    flip (flip x A) {i} = flip x (A.erase i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem dir_cap (f : (I → Bool) → Bool) (y : I → Bool) :
    (dirs f y).card ≤ sensitivity f := by
  change sensitivityAt f y ≤ Finset.univ.sup (sensitivityAt f)
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)

theorem internal_dirs {f : (I → Bool) → Bool} {x : I → Bool} {A : Finset I}
    (hs : f (flip x A) ≠ f x) (hd : deletions f x A) :
    A ⊆ dirs f (flip x A) := by
  intro i hi
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, by rw [flip_erase_one x hi, hd i hi]; exact Ne.symm hs⟩

theorem outside_cap {f : (I → Bool) → Bool} {x : I → Bool} {A : Finset I}
    (hs : f (flip x A) ≠ f x) (hd : deletions f x A) :
    (outside f x A).card + A.card ≤ sensitivity f := by
  have hh := internal_dirs hs hd
  have hc := Finset.card_le_card hh
  have hm := dir_cap f (flip x A)
  rw [outside, Finset.card_sdiff_of_subset hh]
  omega

theorem loss_mem {f : (I → Bool) → Bool} {x : I → Bool} {A : Finset I} {i : I}
    (hi : i ∉ A) (hs : f (flip x A) ≠ f x) (base : f (flip x {i}) = f x)
    (loss : f (flip (flip x {i}) A) = f (flip x {i})) :
    i ∈ outside f x A := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
  rw [← flip_comm_one, loss, base]
  exact Ne.symm hs

theorem fresh_part {H K : Finset (Finset I)} {B C : Finset I}
    (ha : apart H) (hB : B ∈ H) (hk : K ⊆ H) (hb : B ∉ K)
    (hc : C ⊆ B) (hn : C.Nonempty) : C ∉ K := by
  intro h
  obtain ⟨i, hi⟩ := hn
  have hBC : B ≠ C := by rintro rfl; exact hb h
  exact Finset.disjoint_left.mp (ha B hB C (hk h) hBC) (hc hi) hi

theorem apart_part {H K : Finset (Finset I)} {B C : Finset I}
    (ha : apart H) (hB : B ∈ H) (hk : K ⊆ H) (hb : B ∉ K)
    (hc : C ⊆ B) : apart (insert C K) := by
  intro A hA T hT hne
  rcases Finset.mem_insert.mp hA with rfl | hA
  · rcases Finset.mem_insert.mp hT with rfl | hT
    · exact (hne rfl).elim
    · have hBT : B ≠ T := by rintro rfl; exact hb hT
      exact (ha B hB T (hk hT) hBT).mono_left hc
  · rcases Finset.mem_insert.mp hT with rfl | hT
    · have hAB : A ≠ B := by rintro rfl; exact hb hA
      exact (ha A (hk hA) B hB hAB).mono_right hc
    · exact ha A (hk hA) T (hk hT) hne

theorem count_indicator {α : Type} (H : Finset α) (p : α → Prop) :
    (∑ A ∈ H, if p A then (1 : ℕ) else 0) = (H.filter p).card := by
  rw [← Finset.sum_filter]
  simp

theorem incidence_cap {J : Type} (T : Finset I) (H : Finset J) (E : J → Finset I) :
    (∑ i ∈ T, (H.filter fun A => i ∈ E A).card) ≤ ∑ A ∈ H, (E A).card := by
  simp_rw [← count_indicator]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro A hA
  rw [count_indicator]
  apply Finset.card_le_card
  intro i hi
  exact (Finset.mem_filter.mp hi).2

end
end PS



end Problem
