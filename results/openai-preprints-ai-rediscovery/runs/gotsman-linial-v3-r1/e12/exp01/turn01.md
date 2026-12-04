```lean
noncomputable def cgBit (a b : Bool) : ℝ := if a && b then -1 else 1

noncomputable def cgChar {n : ℕ} (s x : Cube n) : ℝ :=
  ∏ j : Fin n, cgBit (s j) (x j)

theorem cgFlipFlip {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

def cgFlip {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := cgFlipFlip i
  right_inv := cgFlipFlip i

theorem cgChar_comm {n : ℕ} (s x : Cube n) : cgChar s x = cgChar x s := by
  unfold cgChar
  apply Finset.prod_congr rfl
  intro j _
  simp [cgBit, Bool.and_comm]

theorem cgChar_flip {n : ℕ} (s x : Cube n) (i : Fin n) :
    cgChar s (flipAt i x) = (if s i then (-1 : ℝ) else 1) * cgChar s x := by
  classical
  have h (j : Fin n) : cgBit (s j) (flipAt i x j) =
      (if j = i then (if s i then (-1 : ℝ) else 1) else 1) * cgBit (s j) (x j) := by
    by_cases hj : j = i
    · subst j
      cases ha : s i <;> cases hb : x i <;> norm_num [cgBit, flipAt, ha, hb]
    · simp [flipAt, hj]
  unfold cgChar
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp

theorem cgChar_flip_left {n : ℕ} (s x : Cube n) (i : Fin n) :
    cgChar (flipAt i s) x = (if x i then (-1 : ℝ) else 1) * cgChar s x := by
  rw [cgChar_comm (flipAt i s), cgChar_flip, cgChar_comm x s]

theorem cgChar_unit {n : ℕ} (s x : Cube n) : cgChar s x * cgChar s x = 1 := by
  unfold cgChar
  rw [← Finset.prod_mul_distrib]
  have h (j : Fin n) : cgBit (s j) (x j) * cgBit (s j) (x j) = 1 := by
    cases ha : s j <;> cases hb : x j <;> norm_num [cgBit, ha, hb]
  simp [h]

theorem cgKernel {n : ℕ} (x y : Cube n) :
    (∑ s : Cube n, cgChar s x * cgChar s y) = if x = y then (2 : ℝ)^n else 0 := by
  classical
  by_cases he : x = y
  · subst y
    simp [cgChar_unit, Cube, Fintype.card_pi]
  · rw [if_neg he]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hall
      exact he (funext hall)
    have h (s : Cube n) : cgChar (flipAt i s) x * cgChar (flipAt i s) y =
        -(cgChar s x * cgChar s y) := by
      simp only [cgChar_flip_left]
      cases ha : x i <;> cases hb : y i <;> simp [ha, hb] at hi ⊢
    have hs := (cgFlip i).sum_comp (fun s => cgChar s x * cgChar s y)
    change (∑ s : Cube n, cgChar (flipAt i s) x * cgChar (flipAt i s) y) =
      ∑ s : Cube n, cgChar s x * cgChar s y at hs
    simp_rw [h] at hs
    rw [Finset.sum_neg_distrib] at hs
    linarith

noncomputable def cgHat {n : ℕ} (f : Cube n → ℝ) (s : Cube n) : ℝ :=
  ((2 : ℝ)^n)⁻¹ * ∑ x : Cube n, f x * cgChar s x

theorem cgInverse {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    (∑ s : Cube n, cgHat f s * cgChar s x) = f x := by
  classical
  calc
    _ = ((2 : ℝ)^n)⁻¹ * ∑ s : Cube n, ∑ y : Cube n,
        f y * (cgChar s y * cgChar s x) := by
      simp only [cgHat, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ((2 : ℝ)^n)⁻¹ * ∑ y : Cube n, f y * ∑ s : Cube n,
        cgChar s y * cgChar s x := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [cgKernel, mul_ite, mul_zero]
      simp [mul_comm (f x)]

theorem cgParseval {n : ℕ} (f g : Cube n → ℝ) :
    (∑ s : Cube n, cgHat f s * cgHat g s) =
      ((2 : ℝ)^n)⁻¹ * ∑ x : Cube n, g x * f x := by
  classical
  calc
    _ = ∑ s : Cube n, ∑ x : Cube n,
        ((2 : ℝ)^n)⁻¹ * (g x * (cgHat f s * cgChar s x)) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [cgHat g, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, cgInverse]
```
