```lean
noncomputable def prInd (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private theorem prIndNonneg (P : Prop) : 0 ≤ prInd P := by
  classical
  unfold prInd
  split <;> norm_num

theorem prExceptionalBudget {Y : Type*} [Fintype Y] (s : Y → ℕ)
    (hs : ∀ y, 1 ≤ s y) (hb : ∑ y, ((s y : ℝ)-2) = 0) :
    (∑ y, prInd (s y ≠ 2)) ≤ 2 * ∑ y, prInd (s y = 1) ∧
    (∑ y, prInd (2 < s y)) ≤ ∑ y, prInd (s y = 1) := by
  classical
  have point (y : Y) :
      prInd (s y ≠ 2) ≤ 2 * prInd (s y = 1) + ((s y : ℝ)-2) ∧
      prInd (2 < s y) ≤ prInd (s y = 1) + ((s y : ℝ)-2) := by
    by_cases h : s y = 1
    · norm_num [prInd, h]
    by_cases g : s y = 2
    · norm_num [prInd, g]
    have ht : 2 < s y := by have := hs y; omega
    have hc : (3 : ℝ) ≤ s y := by exact_mod_cast (show 3 ≤ s y by omega)
    simp [prInd, h, g, ht] <;> linarith
  constructor
  · have H := Finset.sum_le_sum (s := Finset.univ) (fun y _ => (point y).1)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hb, add_zero] using H
  · have H := Finset.sum_le_sum (s := Finset.univ) (fun y _ => (point y).2)
    simpa only [Finset.sum_add_distrib, hb, add_zero] using H

private theorem prIndMono {P Q : Prop} (h : P → Q) : prInd P ≤ prInd Q := by
  classical
  by_cases hp : P
  · simp [prInd, hp, h hp]
  · simpa [prInd, hp] using prIndNonneg Q

noncomputable def prWrong {X : Type*} (S : Finset X) (u v : X → ℝ) : Finset X :=
  S.filter fun x => u x ≠ v x

-- On every two-hit fiber the relation u=v is known. Its signed first
-- moment has degree one. After extending that moment, the same relation
-- holds on singleton fibers; only then extend the degree-two wrong mass.
theorem prFixedRelation {X Y : Type*} [Fintype Y] (S : Y → Finset X)
    (w : Y → X → ℝ) (u v : X → ℝ)
    (hmin : ∀ y, 1 ≤ (S y).card)
    (hbal : ∑ y, (((S y).card : ℝ)-2) = 0)
    (hnz : ∀ y x, x ∈ S y → w y x ≠ 0)
    (hnorm : ∀ y, ∑ x ∈ S y, w y x = 1)
    (hgood : ∀ y, (S y).card = 2 → ∀ x ∈ S y, u x = v x)
    (J M : Y → ℝ)
    (hJ : ∀ y, J y = ∑ x ∈ S y, w y x * (u x-v x))
    (hM : ∀ y, M y = ∑ x ∈ prWrong (S y) u v, w y x)
    (floorJ : (∃ y, J y ≠ 0) →
      (Fintype.card Y : ℝ) ≤ 2 * ∑ y, prInd (J y ≠ 0))
    (floorM : (∃ y, M y ≠ 0) →
      (Fintype.card Y : ℝ) ≤ 4 * ∑ y, prInd (M y ≠ 0))
    (floorSlice : (∃ y, (prWrong (S y) u v).Nonempty) →
      (Fintype.card Y : ℝ) ≤ 2 * ∑ y, ((prWrong (S y) u v).card : ℝ))
    (hδ : 4 * (∑ y, prInd ((S y).card = 1)) < (Fintype.card Y : ℝ)) :
    ∀ y, ∀ x ∈ S y, u x = v x := by
  classical
  let T (y : Y) := prWrong (S y) u v
  obtain ⟨hbad, hlarge⟩ := prExceptionalBudget (fun y => (S y).card) hmin hbal
  have jzero (y : Y) : J y = 0 := by
    by_contra hy
    have hbound : (∑ z, prInd (J z ≠ 0)) ≤ ∑ z, prInd ((S z).card ≠ 2) := by
      apply Finset.sum_le_sum
      intro z _
      apply prIndMono
      intro hj htwo
      apply hj
      rw [hJ]
      exact Finset.sum_eq_zero fun x hx => by rw [hgood z htwo x hx, sub_self, mul_zero]
    linarith only [floorJ ⟨y,hy⟩, hbound, hbad, hδ]
  have agrees (y : Y) (hc : (S y).card ≤ 2) : ∀ x ∈ S y, u x = v x := by
    by_cases h : (S y).card = 2
    · exact hgood y h
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (S y).card = 1 by have := hmin y; omega)
    have h₁ := jzero y
    rw [hJ, ha, Finset.sum_singleton] at h₁
    have h₂ := (mul_eq_zero.mp h₁).resolve_left (hnz y a (by simp [ha]))
    simpa [ha] using sub_eq_zero.mp h₂
  have mzero (y : Y) : M y = 0 := by
    by_contra hy
    have hbound : (∑ z, prInd (M z ≠ 0)) ≤ ∑ z, prInd (2 < (S z).card) := by
      apply Finset.sum_le_sum
      intro z _
      apply prIndMono
      intro hm
      by_contra! h
      apply hm
      rw [hM]
      have he : prWrong (S z) u v = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact hx'.2 (agrees z h x hx'.1)
      simp [he]
    linarith only [floorM ⟨y,hy⟩, hbound, hlarge, hδ]
  have sub (y : Y) : T y ⊆ S y := Finset.filter_subset _ _
  have ltcard (y : Y) : (T y).card < (S y).card := by
    by_contra! h
    have he := Finset.eq_of_subset_of_card_le (sub y) h
    have hh : ∑ x ∈ T y, w y x = 0 := (hM y).symm.trans (mzero y)
    rw [he, hnorm] at hh
    norm_num at hh
  have bound : (∑ y, ((T y).card : ℝ)) ≤ 2 * ∑ y, prInd ((S y).card = 1) := by
    calc
      _ ≤ ∑ y, (2 * prInd ((S y).card = 1) + 2 * (((S y).card : ℝ)-2)) := by
        apply Finset.sum_le_sum
        intro y _
        by_cases hc : (S y).card ≤ 2
        · have hz : T y = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro x hx
            have hx' := Finset.mem_filter.mp hx
            exact hx'.2 (agrees y hc x hx'.1)
          have hh : (S y).card = 1 ∨ (S y).card = 2 := by have := hmin y; omega
          rcases hh with h | h <;> norm_num [prInd, hz, h]
        · have hn : (S y).card ≠ 1 := by omega
          have hs : (3 : ℝ) ≤ (S y).card := by exact_mod_cast (show 3 ≤ (S y).card by omega)
          have ht : ((T y).card : ℝ) + 1 ≤ (S y).card := by
            exact_mod_cast (show (T y).card + 1 ≤ (S y).card from ltcard y)
          simp only [prInd, if_neg hn, mul_zero, zero_add]
          linarith only [ht,hs]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hbal, mul_zero, add_zero]
  intro y x hx
  by_contra h
  have hnon : (T y).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩
  have hf : (Fintype.card Y : ℝ) ≤ 2 * ∑ z, ((T z).card : ℝ) := floorSlice ⟨y,hnon⟩
  linarith only [hf,bound,hδ]
```
