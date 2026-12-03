```lean
def walshMask {n : ℕ} (m : Cube n) : Cube n ≃ Cube n where
  toFun x i := if m i then !(x i) else x i
  invFun x i := if m i then !(x i) else x i
  left_inv x := by funext i; cases h : m i <;> simp [h]
  right_inv x := by funext i; cases h : m i <;> simp [h]

private theorem walshFlipInv {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

private def walshFlipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := walshFlipInv i
  right_inv := walshFlipInv i

theorem walsh_slot_from_pairing {n : ℕ} (f : Cube n → ℝ) (m : Cube n)
    (hf : ∀ x, f x ^ 2 = 1)
    (hp : ∀ i x, 2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
      (f x - f (flipAt i x)) * cubeCoord (walshMask m x) i) :
    averageSensitivity f ≤ Real.sqrt (n : ℝ) := by
  classical
  let Z := fun x : Cube n => ∑ i, cubeCoord (walshMask m x) i
  have hc (i : Fin n) : ((sensitiveVertices f i).card : ℝ) =
      ∑ x : Cube n, f x * cubeCoord (walshMask m x) i := by
    let w := fun x : Cube n => cubeCoord (walshMask m x) i
    have hw (x : Cube n) : w (flipAt i x) = -w x := by
      cases hm : m i <;> cases hx : x i <;> simp [w, walshMask, flipAt, cubeCoord, hm, hx]
    have hperm := (walshFlipEquiv i).sum_comp (fun x => f x * w x)
    change (∑ x : Cube n, f (flipAt i x) * w (flipAt i x)) = ∑ x, f x * w x at hperm
    simp_rw [hw, mul_neg, Finset.sum_neg_distrib] at hperm
    have he := Finset.sum_congr (s := (Finset.univ : Finset (Cube n))) rfl
      (fun x _ => hp i x)
    change (∑ x : Cube n, 2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0)) =
      ∑ x, (f x - f (flipAt i x)) * w x at he
    simp only [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib] at he
    have hcard : (∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        ((sensitiveVertices f i).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [sensitiveVertices]
    change _ = ∑ x, f x * w x
    linarith only [he, hperm, hcard]
  have hflux : averageSensitivity f = (∑ x : Cube n, f x * Z x) / (2 : ℝ)^n := by
    unfold averageSensitivity
    rw [← Finset.sum_div]
    simp_rw [hc]
    rw [Finset.sum_comm]
    simp only [Z, Finset.mul_sum]
  have hm := (block_even_moments n).1 0
  have hm' : (∑ x : Cube n, (∑ i, cubeCoord x i)^2) / (2 : ℝ)^n = n := by
    simpa [blockMoment] using hm
  have hpos : 0 < (2 : ℝ)^n := by positivity
  have hz : (∑ x : Cube n, Z x ^ 2) = (n : ℝ) * (2 : ℝ)^n := by
    calc
      _ = ∑ x : Cube n, (∑ i, cubeCoord x i)^2 :=
        (walshMask m).sum_comp (fun x => (∑ i, cubeCoord x i)^2)
      _ = _ := (div_eq_iff hpos.ne').mp hm'
  have hone : (∑ x : Cube n, f x ^ 2) = (2 : ℝ)^n := by
    simp [hf, Cube, Fintype.card_pi]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n)) f Z
  rw [hone, hz] at hcs
  rw [hflux, div_le_iff₀ hpos]
  have hr : (Real.sqrt (n : ℝ) * (2 : ℝ)^n)^2 =
      (2 : ℝ)^n * ((n : ℝ) * (2 : ℝ)^n) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
    ring
  calc
    _ ≤ |∑ x : Cube n, f x * Z x| := le_abs_self _
    _ ≤ |Real.sqrt (n : ℝ) * (2 : ℝ)^n| := sq_le_sq.mp (hr.symm ▸ hcs)
    _ = _ := abs_of_nonneg (by positivity)

private theorem walshPairScalar (u v s : ℝ) (hs : s = 1 ∨ s = -1)
    (ho : 0 ≤ (u-v)*s) :
    2 * (if thresholdSign u ≠ thresholdSign v then (1 : ℝ) else 0) =
      (thresholdSign u - thresholdSign v) * s := by
  rcases hs with hs | hs <;> subst s <;> by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;>
    norm_num [thresholdSign, hu, hv] at * <;> linarith

theorem walsh_affine_slot_bound {n : ℕ} (b : ℝ) (a : Fin n → ℝ) :
    averageSensitivity (fun x : Cube n => thresholdSign (b + ∑ j, a j * cubeCoord x j))
      ≤ Real.sqrt (n : ℝ) := by
  classical
  let m : Cube n := fun i => decide (a i < 0)
  let u := fun x : Cube n => b + ∑ j, a j * cubeCoord x j
  apply walsh_slot_from_pairing _ m
  · intro x
    unfold thresholdSign
    split_ifs <;> norm_num
  · intro i x
    change 2 * (if thresholdSign (u x) ≠ thresholdSign (u (flipAt i x)) then (1 : ℝ) else 0) = _
    apply walshPairScalar
    · unfold cubeCoord
      split_ifs <;> simp
    · have hsum : (∑ j : Fin n, (a j * cubeCoord x j - a j * cubeCoord (flipAt i x) j))
          = 2 * a i * cubeCoord x i := by
        rw [Finset.sum_eq_single i]
        · cases hx : x i <;> simp [cubeCoord, flipAt, hx] <;> ring
        · intro j _ hji
          simp [cubeCoord, flipAt, Function.update_of_ne hji]
        · simp
      rw [Finset.sum_sub_distrib] at hsum
      have hd : u x - u (flipAt i x) = 2 * a i * cubeCoord x i := by
        dsimp only [u]
        linarith only [hsum]
      rw [hd]
      by_cases ha : a i < 0 <;> cases hx : x i <;>
        simp [m, walshMask, cubeCoord, ha, hx] <;> linarith
```
