```lean
namespace DeletionGlue

abbrev Without {V : Type} (d : V) := {i : V // i ≠ d}

abbrev subrel {V : Type} (r : V → V → Prop) (d : V) :
    Without d → Without d → Prop := fun i j => r i.val j.val

variable {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)

def sole (d i j : V) : Prop :=
  j ∈ secondNeighbors r i ∧ ∀ k, r i k → r k j → k = d

theorem mem_first (d : V) (i j : Without d) :
    j ∈ firstNeighbors (subrel r d) i ↔ j.val ∈ firstNeighbors r i.val := by
  classical
  simp [firstNeighbors, subrel]

theorem mem_second_iff {W : Type} [Fintype W] (R : W → W → Prop) (i j : W) :
    j ∈ secondNeighbors R i ↔ j ≠ i ∧ ¬ R i j ∧ ∃ k, R i k ∧ R k j := by
  classical
  simp [secondNeighbors]

theorem mem_second (d : V) (i j : Without d) :
    j ∈ secondNeighbors (subrel r d) i ↔
      j.val ∈ secondNeighbors r i.val ∧ ¬ sole r d i.val j.val := by
  rw [mem_second_iff]
  constructor
  · rintro ⟨hne, hn, k, hik, hkj⟩
    exact ⟨(mem_second_iff r _ _).2
      ⟨fun h => hne (Subtype.ext h), hn, k.val, hik, hkj⟩,
      fun h => k.property (h.2 k.val hik hkj)⟩
  · rintro ⟨hs, hns⟩
    obtain ⟨hne, hn, _⟩ := (mem_second_iff r _ _).1 hs
    refine ⟨fun h => hne (congrArg Subtype.val h), hn, ?_⟩
    by_contra hnone
    apply hns
    refine ⟨hs, fun k hik hkj => ?_⟩
    by_contra hk
    exact hnone ⟨⟨k, hk⟩, hik, hkj⟩

open Classical in
theorem entry (d : V) (i j : Without d) :
    signedNeighbor (subrel r d) i j =
      signedNeighbor r i.val j.val + (if sole r d i.val j.val then 1 else 0) := by
  by_cases h : sole r d i.val j.val
  · simp [signedNeighbor, mem_first, mem_second, h, h.1]
  · simp [signedNeighbor, mem_first, mem_second, h]

open Classical in
theorem residual_identity (d : V) (y : Without d → ℤ) (j : Without d) :
    (∑ i, y i * signedNeighbor (subrel r d) i j) =
      (∑ i, y i * signedNeighbor r i.val j.val) +
        ∑ i, if sole r d i.val j.val then y i else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [entry, mul_add]
  by_cases h : sole r d i.val j.val <;> simp [h]

theorem surviving_nonpos (d : V) (y : Without d → ℤ) (hy : ∀ i, 0 ≤ y i)
    (hd : ∀ j, (∑ i, y i * signedNeighbor (subrel r d) i j) ≤ 0)
    (j : Without d) : (∑ i, y i * signedNeighbor r i.val j.val) ≤ 0 := by
  classical
  have h := hd j
  rw [residual_identity] at h
  have hslack : 0 ≤ ∑ i, if sole r d i.val j.val then y i else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split <;> simp [hy]
  omega

end DeletionGlue
```
