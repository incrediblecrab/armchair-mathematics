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


noncomputable def chWt {I : Type} (w : ℕ → ℕ) (F : Finset (Finset I)) : ℕ :=
  ∑ A ∈ F, w A.card

def ChPack {I : Type} (k : ℕ) (f : (I → Bool) → Bool) (x : I → Bool)
    (F : Finset (Finset I)) : Prop :=
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
  ∀ A ∈ F, A.Nonempty ∧ A.card ≤ k ∧ f (flip x A) ≠ f x

def ChBest {I : Type} (k : ℕ) (w : ℕ → ℕ) (f : (I → Bool) → Bool)
    (F : Finset (Finset I)) : Prop :=
  ∀ y G, ChPack k f y G → chWt w G ≤ chWt w F

theorem ch_flip_comm {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext j
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [flip, ha, hb]

theorem ch_flip_erase {I : Type} (x : I → Bool) (B : Finset I) {i : I} (hi : i ∈ B) :
    flip (flip x {i}) (B.erase i) = flip x B := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    simp [flip, hi]
  · by_cases hb : j ∈ B <;> simp [flip, hj, hb]

theorem ch_compare {I : Type} {k : ℕ} {w : ℕ → ℕ} {f : (I → Bool) → Bool}
    {x y : I → Bool} {F : Finset (Finset I)} {B D : Finset I}
    (hv : ChPack k f x F) (ho : ChBest k w f F) (hB : B ∈ F)
    (hD : D.Nonempty) (hsub : D ⊆ B) (hsens : f (flip y D) ≠ f y)
    (p : Finset I → Prop) [DecidablePred p]
    (hkeep : ∀ A ∈ F.erase B, ¬p A → f (flip y A) ≠ f y) :
    w D.card ≤ w B.card + ∑ A ∈ F, (if p A then w A.card else 0) := by
  classical
  let K := (F.erase B).filter fun A => ¬p A
  have hk (A) (ha : A ∈ K) : A ≠ B ∧ A ∈ F ∧ ¬p A := by
    simpa [K, and_assoc] using ha
  have hdj (A) (ha : A ∈ K) : Disjoint D A := by
    exact (hv.1 B hB A (hk A ha).2.1 (Ne.symm (hk A ha).1)).mono_left hsub
  have hn : D ∉ K := by
    intro hd
    obtain ⟨i, hi⟩ := hD
    exact Finset.disjoint_left.mp (hdj D hd) hi hi
  have hnew : ChPack k f y (insert D K) := by
    constructor
    · intro A ha E he hne
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp he with rfl | he
      · exact (hne rfl).elim
      · exact hdj _ he
      · exact (hdj _ ha).symm
      · exact hv.1 _ (hk _ ha).2.1 _ (hk _ he).2.1 hne
    · intro A ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨hD, (Finset.card_le_card hsub).trans (hv.2 B hB).2.1, hsens⟩
      · have hh := hk _ ha
        exact ⟨(hv.2 _ hh.2.1).1, (hv.2 _ hh.2.1).2.1,
          hkeep _ (Finset.mem_erase.mpr ⟨hh.1, hh.2.1⟩) hh.2.2⟩
  have hm := ho y _ hnew
  simp only [chWt, Finset.sum_insert hn] at hm
  have hsplit : (∑ A ∈ K, w A.card) +
      (∑ A ∈ F.erase B, (if p A then w A.card else 0)) =
      ∑ A ∈ F.erase B, w A.card := by
    simp only [K, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : p A <;> simp [h]
  have hwhole := Finset.add_sum_erase F (fun A : Finset I => w A.card) hB
  have hle : (∑ A ∈ F.erase B, (if p A then w A.card else 0)) ≤
      ∑ A ∈ F, (if p A then w A.card else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by simp)
  omega

noncomputable def chOutside {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (A : Finset I) : Finset I :=
  (Finset.univ.filter fun i => f (flip (flip x A) {i}) ≠ f (flip x A)) \ A

theorem ch_move {I : Type} [Fintype I] {k : ℕ} {w : ℕ → ℕ} {f : (I → Bool) → Bool}
    {x : I → Bool} {F : Finset (Finset I)} {B : Finset I} {i : I}
    (hv : ChPack k f x F) (ho : ChBest k w f F) (hB : B ∈ F) (hi : i ∈ B)
    (hne : (B.erase i).Nonempty) (hbase : f (flip x {i}) = f x) :
    w (B.erase i).card ≤ w B.card + ∑ A ∈ F,
      (if i ∈ chOutside f x A then w A.card else 0) := by
  classical
  apply ch_compare hv ho hB hne (Finset.erase_subset _ _) (y := flip x {i})
  · rw [ch_flip_erase x B hi, hbase]
    exact (hv.2 B hB).2.2
  · intro A ha h
    obtain ⟨hab, haF⟩ := Finset.mem_erase.mp ha
    have hiA : i ∉ A := fun hh =>
      Finset.disjoint_left.mp (hv.1 A haF B hB hab) hh hi
    have heq : f (flip (flip x A) {i}) = f (flip x A) := by
      by_contra hne'
      exact h (by simp [chOutside, hiA, hne'])
    rw [ch_flip_comm, heq, hbase]
    exact (hv.2 A haF).2.2



end Problem
