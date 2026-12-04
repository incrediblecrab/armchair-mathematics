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
      change cgHat f s * (((2 : ℝ)^n)⁻¹ * ∑ x, g x * cgChar s x) = _
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, cgInverse]

noncomputable def cgSlope {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  if x i then v x - v (flipAt i x) else v (flipAt i x) - v x

noncomputable def cgWitness {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  cubeCoord x i * thresholdSign (cgSlope v i x)

theorem cgFlip_bit {n : ℕ} (x : Cube n) (i : Fin n) : (flipAt i x) i = !(x i) := by
  simp [flipAt]

theorem cgSlope_flip {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    cgSlope v i (flipAt i x) = cgSlope v i x := by
  cases h : x i <;> simp [cgSlope, cgFlip_bit, cgFlipFlip, h]

theorem cgWitness_flip {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    cgWitness v i (flipAt i x) = -cgWitness v i x := by
  cases h : x i <;> simp [cgWitness, cgSlope_flip, cubeCoord, cgFlip_bit, h]

theorem cgEdgeReal (a b : ℝ) :
    thresholdSign a * thresholdSign (a-b) + thresholdSign b * -thresholdSign (a-b) =
      if thresholdSign a ≠ thresholdSign b then 2 else 0 := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hd : 0 ≤ a-b <;>
    norm_num [thresholdSign, ha, hb, hd] <;> linarith

theorem cgEdgePair {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    thresholdSign (v x) * cgWitness v i x +
      thresholdSign (v (flipAt i x)) * cgWitness v i (flipAt i x) =
        if thresholdSign (v x) ≠ thresholdSign (v (flipAt i x)) then 2 else 0 := by
  rw [cgWitness_flip]
  cases hx : x i with
  | false =>
    simpa [cgWitness, cgSlope, cubeCoord, hx, add_comm, ne_comm] using
      cgEdgeReal (v (flipAt i x)) (v x)
  | true =>
    simpa [cgWitness, cgSlope, cubeCoord, hx] using cgEdgeReal (v x) (v (flipAt i x))

theorem cgFlux {n : ℕ} (v : Cube n → ℝ) :
    averageSensitivity (fun x => thresholdSign (v x)) =
      ∑ i : Fin n, ∑ s : Cube n,
        cgHat (cgWitness v i) s * cgHat (fun x => thresholdSign (v x)) s := by
  classical
  let f : Cube n → ℝ := fun x => thresholdSign (v x)
  unfold averageSensitivity
  apply Finset.sum_congr rfl
  intro i _
  rw [cgParseval]
  change ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n =
    ((2 : ℝ)^n)⁻¹ * ∑ x, f x * cgWitness v i x
  have reindex := (cgFlip i).sum_comp (fun x => f x * cgWitness v i x)
  change (∑ x, f (flipAt i x) * cgWitness v i (flipAt i x)) = ∑ x, f x * cgWitness v i x
    at reindex
  have pair : 2 * (∑ x, f x * cgWitness v i x) = 2 * ((sensitiveVertices f i).card : ℝ) := calc
    _ = (∑ x, f x * cgWitness v i x) + ∑ x, f (flipAt i x) * cgWitness v i (flipAt i x) := by
      rw [reindex, two_mul]
    _ = ∑ x : Cube n, if f x ≠ f (flipAt i x) then (2 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => cgEdgePair v i x
    _ = _ := by simp [← Finset.sum_filter, sensitiveVertices, mul_comm]
  have he : ∑ x, f x * cgWitness v i x = ((sensitiveVertices f i).card : ℝ) := by
    linarith only [pair]
  rw [he, div_eq_inv_mul]

theorem cgHat_cancel {n : ℕ} (g : Cube n → ℝ) (s : Cube n) (j : Fin n)
    (h : ∀ x, g (flipAt j x) * cgChar s (flipAt j x) = -(g x * cgChar s x)) :
    cgHat g s = 0 := by
  have he := (cgFlip j).sum_comp (fun x => g x * cgChar s x)
  change (∑ x, g (flipAt j x) * cgChar s (flipAt j x)) = ∑ x, g x * cgChar s x at he
  simp_rw [h] at he
  rw [Finset.sum_neg_distrib] at he
  have hz : (∑ x, g x * cgChar s x) = 0 := by linarith only [he]
  simp [cgHat, hz]

#check MvPolynomial.eval_eq
#check MvPolynomial.eval_monomial
#check MvPolynomial.as_sum
#check Finset.sum_mul_sq_le_sq_mul_sq
#check Finsupp.prod
#check Fintype.sum_prod_type
```
