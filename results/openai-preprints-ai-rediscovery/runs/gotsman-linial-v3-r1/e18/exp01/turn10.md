```lean
theorem cgFitBudget {Y : Type*} [Fintype Y] (s o : Y → ℕ)
    (hpos : ∀ y, 1 ≤ s y) (hle : ∀ y, o y ≤ s y)
    (hmean : (∑ y, s y) = 2 * Fintype.card Y) :
    (∑ y, o y) ≤
      2 * (∑ y, if s y = 1 then 1 else 0) +
      2 * (∑ y, if 2 < s y then 1 else 0) +
      2 * (∑ y, if s y = 2 ∧ o y ≠ 0 then 1 else 0) := by
  classical
  have point (y : Y) :
      o y + 2 ≤ s y + 2 * (if s y = 1 then 1 else 0) +
        2 * (if 2 < s y then 1 else 0) +
        2 * (if s y = 2 ∧ o y ≠ 0 then 1 else 0) := by
    have := hpos y
    have := hle y
    split_ifs <;> omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => point y)
  have hc : (∑ _y : Y, (2 : ℕ)) = 2 * Fintype.card Y := by simp [Nat.mul_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hc, hmean] at h
  omega

theorem cgAllTwoOfCovered {X Y : Type*} [Fintype Y] [DecidableEq X]
    (H : Y → Finset X) (a b : Y → X)
    (hcov : ∀ y, H y ⊆ {a y, b y})
    (hmean : (∑ y, (H y).card) = 2 * Fintype.card Y) :
    ∀ y, (H y).card = 2 := by
  classical
  have hle (y : Y) : (H y).card ≤ 2 := by
    apply (Finset.card_le_card (hcov y)).trans
    by_cases h : a y = b y <;> simp [h]
  intro z
  by_contra hn
  have hz := hle z
  have pt (y : Y) : (H y).card + (if y = z then 1 else 0) ≤ 2 := by
    by_cases h : y = z
    · subst y
      simpa using (show (H z).card + 1 ≤ 2 by omega)
    · simpa [h] using hle y
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => pt y)
  have hc : (∑ _y : Y, (2 : ℕ)) = 2 * Fintype.card Y := by simp [Nat.mul_comm]
  simp only [Finset.sum_add_distrib, hc, hmean] at h
  simp at h

noncomputable def cgFiberMiss {X Y : Type*} [DecidableEq X] (H : Y → Finset X)
    (a b : Y → X) (y : Y) : ℕ :=
  ((H y).filter (fun x => x ≠ a y ∧ x ≠ b y)).card

theorem cgBudgetRigidity {X Y : Type*} [Fintype Y] [DecidableEq X]
    (H : Y → Finset X) (a b : Y → X)
    (hpos : ∀ y, 1 ≤ (H y).card)
    (hmean : (∑ y, (H y).card) = 2 * Fintype.card Y)
    (hfloor : (∃ y, 0 < cgFiberMiss H a b y) →
      Fintype.card Y ≤ 4 * (∑ y, cgFiberMiss H a b y))
    (hfit :
      8 * ((∑ y, if (H y).card = 1 then 1 else 0) +
           (∑ y, if 2 < (H y).card then 1 else 0) +
           (∑ y, if (H y).card = 2 ∧ cgFiberMiss H a b y ≠ 0 then 1 else 0)) <
        Fintype.card Y) :
    ∀ y, (H y).card = 2 := by
  classical
  have hle (y : Y) : cgFiberMiss H a b y ≤ (H y).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hbound := cgFitBudget (fun y => (H y).card) (cgFiberMiss H a b)
    hpos hle hmean
  apply cgAllTwoOfCovered H a b _ hmean
  intro y x hx
  by_contra hn
  have hne : x ≠ a y ∧ x ≠ b y := by simpa using hn
  have hm : 0 < cgFiberMiss H a b y := Finset.card_pos.mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx,hne⟩⟩
  have hf := hfloor ⟨y,hm⟩
  omega

theorem cgMissReindex {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] (e : (Y × X) ≃ Z) (outside : Finset Z)
    (H : Y → Finset X) (a b : Y → X)
    (he : ∀ y x, e (y,x) ∈ outside ↔ x ∈ H y ∧ x ≠ a y ∧ x ≠ b y) :
    outside.card = ∑ y, cgFiberMiss H a b y := by
  classical
  let w (z : Z) : ℕ := if z ∈ outside then 1 else 0
  have hall : (Finset.univ.filter fun z : Z => z ∈ outside) = outside := by
    ext z
    simp
  have hlocal (y : Y) :
      (Finset.univ.filter fun x : X => e (y,x) ∈ outside) =
      (H y).filter (fun x => x ≠ a y ∧ x ≠ b y) := by
    ext x
    simp [he]
  calc
    outside.card = (Finset.univ.filter fun z : Z => z ∈ outside).card :=
      congrArg Finset.card hall.symm
    _ = ∑ z, w z := Finset.card_filter _ _
    _ = ∑ u : Y × X, w (e u) := (e.sum_comp w).symm
    _ = ∑ y : Y, ∑ x : X, w (e (y,x)) := Fintype.sum_prod_type _
    _ = ∑ y, cgFiberMiss H a b y := by
      apply Finset.sum_congr rfl
      intro y _
      change (∑ x : X, if e (y,x) ∈ outside then 1 else 0) = _
      rw [← Finset.card_filter, hlocal]
      rfl
```
