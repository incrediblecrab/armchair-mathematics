```lean
noncomputable def vcG (a : ℝ) : ℝ :=
  if a < 0 then -1 else if 0 < a then 1 else 0

noncomputable def vcExit (a b : ℝ) : ℝ :=
  if vcG a = 0 then 0 else if vcG a = vcG b then 0 else 1

noncomputable def vcSlope {n : ℕ} (q : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  cubeCoord x i * (q x - q (flipAt i x)) / 2

theorem vcFlip_twice {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

theorem vcCoord_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

theorem vcSlope_flip {n : ℕ} (q : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    vcSlope q i (flipAt i x) = vcSlope q i x := by
  unfold vcSlope
  rw [vcCoord_flip, vcFlip_twice]
  ring

set_option maxHeartbeats 2000000 in
theorem vcPair (a b s : ℝ) (hs : s = 1 ∨ s = -1) :
    vcExit a b + vcExit b a =
      (vcG a - vcG b) * s * thresholdSign (s * (a-b) / 2) := by
  rcases hs with rfl | rfl <;>
    unfold vcExit vcG thresholdSign <;>
    split_ifs <;> norm_num at * <;> linarith

theorem vcSum_flip {n : ℕ} (i : Fin n) (h : Cube n → ℝ) :
    (∑ x : Cube n, h (flipAt i x)) = ∑ x : Cube n, h x := by
  let e : Cube n ≃ Cube n :=
    ⟨flipAt i, flipAt i, vcFlip_twice i, vcFlip_twice i⟩
  exact e.sum_comp h

theorem vcEdgeFlux {n : ℕ} (q : Cube n → ℝ) (i : Fin n) :
    (∑ x : Cube n, vcExit (q x) (q (flipAt i x))) =
      ∑ x : Cube n, vcG (q x) * (cubeCoord x i * thresholdSign (vcSlope q i x)) := by
  let b := fun x : Cube n => vcExit (q x) (q (flipAt i x))
  let w := fun x : Cube n => vcG (q x) * (cubeCoord x i * thresholdSign (vcSlope q i x))
  have h (x : Cube n) : b x + b (flipAt i x) = w x + w (flipAt i x) := by
    dsimp only [b, w]
    rw [vcFlip_twice, vcCoord_flip, vcSlope_flip]
    have hs : cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
      cases hx : x i <;> simp [cubeCoord, hx]
    rw [vcPair _ _ _ hs]
    unfold vcSlope
    ring
  change (∑ x, b x) = ∑ x, w x
  have H : (∑ x, (b x + b (flipAt i x))) = ∑ x, (w x + w (flipAt i x)) :=
    Finset.sum_congr rfl fun x _ => h x
  simp only [Finset.sum_add_distrib, vcSum_flip] at H
  linarith only [H]

theorem vcTotalFlux {n : ℕ} (q : Cube n → ℝ) :
    (∑ i : Fin n, ∑ x : Cube n, vcExit (q x) (q (flipAt i x))) =
      ∑ x : Cube n, vcG (q x) *
        ∑ i : Fin n, cubeCoord x i * thresholdSign (vcSlope q i x) := by
  simp_rw [vcEdgeFlux, Finset.mul_sum]
  exact Finset.sum_comm

theorem vcActiveMajorant {n : ℕ} (q Z : Cube n → ℝ)
    (hZ : ∀ x, q x ≠ 0 →
      |∑ i : Fin n, cubeCoord x i * thresholdSign (vcSlope q i x)| ≤ Z x) :
    (∑ i : Fin n, ∑ x : Cube n, vcExit (q x) (q (flipAt i x))) ≤
      ∑ x : Cube n, if q x = 0 then 0 else Z x := by
  rw [vcTotalFlux]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : q x = 0
  · simp [hx, vcG]
  · rw [if_neg hx]
    rcases lt_or_gt_of_ne hx with hn | hp
    · simp only [vcG, if_pos hn, neg_one_mul]
      exact (neg_le_abs _).trans (hZ x hx)
    · simp only [vcG, if_neg (not_lt.mpr hp.le), if_pos hp, one_mul]
      exact (le_abs_self _).trans (hZ x hx)
```
