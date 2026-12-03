```lean
theorem lxFlip_twice {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

def lxFlipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := lxFlip_twice i
  right_inv := lxFlip_twice i

theorem lxCoord_flip {n : ℕ} (i j : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) j = if j = i then -cubeCoord x j else cubeCoord x j := by
  by_cases h : j = i
  · subst j
    cases e : x i <;> simp [cubeCoord, flipAt, e]
  · simp [cubeCoord, flipAt, h]

theorem lxFlip_pair {n : ℕ} (i : Fin n) (g : Cube n → ℝ) :
    (∑ x, cubeCoord x i * g (flipAt i x)) = -(∑ x, cubeCoord x i * g x) := by
  calc
    _ = ∑ x, cubeCoord (flipAt i x) i * g (flipAt i (flipAt i x)) :=
      ((lxFlipEquiv i).sum_comp (fun x => cubeCoord x i * g (flipAt i x))).symm
    _ = _ := by simp [lxCoord_flip, lxFlip_twice, Finset.sum_neg_distrib]

theorem lxCoord_gram {n : ℕ} (i j : Fin n) :
    (∑ x : Cube n, cubeCoord x i * cubeCoord x j) =
      if i = j then (Fintype.card (Cube n) : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    have one (x : Cube n) : cubeCoord x i * cubeCoord x i = 1 := by
      cases e : x i <;> simp [cubeCoord, e]
    simp [one]
  · have hh := lxFlip_pair i (fun x : Cube n => cubeCoord x j)
    simp only [lxCoord_flip, if_neg (Ne.symm h)] at hh
    rw [if_neg h]
    linarith

theorem lxLinear_energy {n : ℕ} (a : Fin n → ℝ) :
    (∑ x : Cube n, (∑ i, a i * cubeCoord x i)^2) =
      (Fintype.card (Cube n) : ℝ) * ∑ i, (a i)^2 := by
  classical
  calc
    _ = ∑ x : Cube n, ∑ i : Fin n, ∑ j : Fin n,
        (a i * a j) * (cubeCoord x i * cubeCoord x j) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin n, ∑ j : Fin n, (a i * a j) *
        (∑ x : Cube n, cubeCoord x i * cubeCoord x j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = ∑ i : Fin n, (a i * a i) * (Fintype.card (Cube n) : ℝ) := by
      simp [lxCoord_gram, mul_ite]
    _ = _ := by rw [← Finset.sum_mul, mul_comm]; simp [pow_two]

-- For the ternary sign g of a sparse block, the two sides are
-- (2^n B)^2 and (2^n)^2 n ρ. Affine threshold blocks satisfy the
-- orientation hypothesis even at ties, as do the affine free-coordinate
-- slices that remain for degree two after imposing a parity constraint.
theorem lxSparse_unate {n : ℕ} (g : Cube n → ℝ) (ori : Cube n)
    (hu : ∀ i x, x i = ori i → g (flipAt i x) ≤ g x) :
    ((∑ i : Fin n, ∑ x : Cube n, |g x - g (flipAt i x)|) / 2)^2 ≤
      (∑ x : Cube n, (g x)^2) * ((Fintype.card (Cube n) : ℝ) * n) := by
  classical
  have hab (i : Fin n) (x : Cube n) :
      |g x - g (flipAt i x)| = cubeCoord ori i *
        (cubeCoord x i * g x - cubeCoord x i * g (flipAt i x)) := by
    by_cases h : x i = ori i
    · rw [abs_of_nonneg (sub_nonneg.mpr (hu i x h))]
      cases e : ori i <;> simp [cubeCoord, h, e] <;> ring
    · have h' : (flipAt i x) i = ori i := by
        cases e : x i <;> cases f : ori i <;> simp_all [flipAt]
      have hle := hu i (flipAt i x) h'
      rw [lxFlip_twice] at hle
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      cases e : x i <;> cases f : ori i <;> simp_all [cubeCoord] <;> ring
  have pair (i : Fin n) : (∑ x : Cube n, |g x - g (flipAt i x)|) =
      2 * ∑ x : Cube n, g x * (cubeCoord ori i * cubeCoord x i) := by
    simp_rw [hab i]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, lxFlip_pair i g]
    have rearr (x : Cube n) : g x * (cubeCoord ori i * cubeCoord x i) =
        cubeCoord ori i * (cubeCoord x i * g x) := by ring
    simp_rw [rearr, ← Finset.mul_sum]
    ring
  have flux : (∑ i : Fin n, ∑ x : Cube n, |g x - g (flipAt i x)|) / 2 =
      ∑ x : Cube n, g x * (∑ i, cubeCoord ori i * cubeCoord x i) := by
    calc
      _ = ∑ i : Fin n, ∑ x : Cube n, g x * (cubeCoord ori i * cubeCoord x i) := by
        simp_rw [pair]
        rw [← Finset.mul_sum]
        ring
      _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  have unit (i : Fin n) : (cubeCoord ori i)^2 = 1 := by
    cases e : ori i <;> simp [cubeCoord, e]
  rw [flux]
  calc
    _ ≤ (∑ x : Cube n, (g x)^2) *
        ∑ x : Cube n, (∑ i, cubeCoord ori i * cubeCoord x i)^2 := by
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [lxLinear_energy]; simp [unit]
```
