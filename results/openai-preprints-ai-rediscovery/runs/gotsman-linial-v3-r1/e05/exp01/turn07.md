```lean
noncomputable def scNZ {X : Type*} [Fintype X] (f : X → ℝ) : Finset X := by
  classical
  exact Finset.univ.filter fun x => f x ≠ 0

theorem scDifferenceSupport {X : Type*} [Fintype X] (f g : X → ℝ) :
    (scNZ (fun x => f x - g x)).card ≤ (scNZ f).card + (scNZ g).card := by
  classical
  apply le_trans (Finset.card_le_card (show scNZ (fun x => f x - g x) ⊆
      scNZ f ∪ scNZ g from ?_)) (Finset.card_union_le _ _)
  intro x hx
  simp only [scNZ, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, sub_ne_zero] at hx ⊢
  by_contra! h
  exact hx (h.1.trans h.2.symm)

theorem scSupportBudget {Y : Type*} [Fintype Y] (U V D : Y → ℝ) (L : ℝ)
    (hL : 2 ≤ L) (hU : ∀ y, 1 ≤ U y) (hV : ∀ y, 1 ≤ V y)
    (hD : ∀ y, D y ≤ U y + V y) (hgap : ∀ y, D y = 0 ∨ L ≤ D y)
    (hmin : 2 * (Fintype.card Y : ℝ) ≤ ∑ y, D y) :
    (4*L-4) * (Fintype.card Y : ℝ) ≤ L * ∑ y, (U y + V y) := by
  have hp (y : Y) : 2*L + (L-2)*D y ≤ L*(U y + V y) := by
    rcases hgap y with hz | hz
    · rw [hz, mul_zero, add_zero]
      nlinarith only [mul_nonneg (show 0 ≤ L by linarith)
        (show 0 ≤ U y + V y - 2 by linarith only [hU y, hV y])]
    · nlinarith only [mul_nonneg (show 0 ≤ L by linarith)
        (sub_nonneg.mpr (hD y)), hz]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hp y)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hm := mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr hL)
  rw [Finset.sum_add_distrib]
  linarith only [hs, hm]

theorem scMissingSelectorGap {X Y : Type*} [Fintype X] [Fintype Y]
    (f g : Y → X → ℝ)
    (hf : ∀ y, (scNZ (f y)).Nonempty) (hg : ∀ y, (scNZ (g y)).Nonempty)
    (hd : ∀ y, (scNZ (fun x => f y x - g y x)).card = 0 ∨
      4 ≤ (scNZ (fun x => f y x - g y x)).card)
    (hmin : 2 * Fintype.card Y ≤ ∑ y, (scNZ (fun x => f y x - g y x)).card) :
    3 * Fintype.card Y ≤ ∑ y, ((scNZ (f y)).card + (scNZ (g y)).card) := by
  have h := scSupportBudget
    (fun y => ((scNZ (f y)).card : ℝ))
    (fun y => ((scNZ (g y)).card : ℝ))
    (fun y => ((scNZ (fun x => f y x - g y x)).card : ℝ)) 4 (by norm_num)
    (fun y => by exact_mod_cast Finset.card_pos.mpr (hf y))
    (fun y => by exact_mod_cast Finset.card_pos.mpr (hg y))
    (fun y => by exact_mod_cast scDifferenceSupport (f y) (g y))
    (fun y => by rcases hd y with h | h <;> [left; right] <;> exact_mod_cast h)
    (by exact_mod_cast hmin)
  have hr : 3 * (Fintype.card Y : ℝ) ≤
      ∑ y, (((scNZ (f y)).card : ℝ) + ((scNZ (g y)).card : ℝ)) := by
    linarith only [h]
  exact_mod_cast hr

-- On singleton fibers every next-to-top coefficient ratio hits one of two targets.
-- Two unequal positive affine increments already preclude hit probability > 1/2.
theorem scPairHits (t a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (targets : Finset ℝ) (ht : targets.card ≤ 2) :
    (Finset.univ.filter (fun x : Bool × Bool =>
      t + (if x.1 then a else 0) + (if x.2 then b else 0) ∈ targets)).card ≤ 2 := by
  classical
  let F := fun x : Bool × Bool =>
    t + (if x.1 then a else 0) + (if x.2 then b else 0)
  have hi : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    cases x <;> cases y <;> cases u <;> cases v <;>
      simp_all [F] <;> exfalso <;> apply hab <;> linarith
  let S := Finset.univ.filter fun x => F x ∈ targets
  change S.card ≤ 2
  calc
    S.card = (S.image F).card := (Finset.card_image_of_injective S hi).symm
    _ ≤ targets.card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    _ ≤ 2 := ht
```
