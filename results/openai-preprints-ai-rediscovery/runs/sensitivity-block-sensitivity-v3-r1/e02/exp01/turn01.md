```lean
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
```
