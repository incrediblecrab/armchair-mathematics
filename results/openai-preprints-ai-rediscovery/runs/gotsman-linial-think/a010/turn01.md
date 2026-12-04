```lean
private theorem cp_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [flipAt]
  · simp [flipAt, hk]

private theorem cp_neg {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

private theorem cp_other {n : ℕ} (i j : Fin n) (x : Cube n) (h : j ≠ i) :
    cubeCoord (flipAt i x) j = cubeCoord x j := by
  simp [cubeCoord, flipAt, h]

private theorem cp_comm {n : ℕ} (i j : Fin n) (x : Cube n) (h : i ≠ j) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [flipAt, h, Ne.symm h]
  · by_cases hj : k = j
    · subst k
      simp [flipAt, h, Ne.symm h]
    · simp [flipAt, hi, hj]

private theorem cp_parts {n : ℕ} (i : Fin n) (a b : Cube n → ℝ)
    (ha : ∀ x, a (flipAt i x) = a x) :
    (∑ x : Cube n, cubeCoord x i * a x * b x) =
      ∑ x : Cube n, a x * vcSlope b i x := by
  classical
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, cp_back i, cp_back i⟩
  let v (x : Cube n) := cubeCoord x i * a x * b x
  have hs : (∑ x : Cube n, v (flipAt i x)) = ∑ x : Cube n, v x := e.sum_comp v
  have hd : (∑ x : Cube n, (v x + v (flipAt i x))) =
      ∑ x : Cube n, 2 * (a x * vcSlope b i x) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [v, cp_neg, ha, vcSlope]
    ring
  rw [Finset.sum_add_distrib, hs, ← Finset.mul_sum] at hd
  change (∑ x : Cube n, v x) = _
  linarith only [hd]

private theorem cp_second_moment {n : ℕ} (r : Fin n → Cube n → ℝ)
    (hr : ∀ i x, r i (flipAt i x) = r i x) :
    (∑ x : Cube n, (∑ i : Fin n, cubeCoord x i * r i x)^2) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n,
        if i = j then (r i x)^2 else vcSlope (r i) j x * vcSlope (r j) i x := by
  classical
  calc
    _ = ∑ x : Cube n, ∑ i : Fin n, ∑ j : Fin n,
          (cubeCoord x i * r i x) * (cubeCoord x j * r j x) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n,
          (cubeCoord x i * r i x) * (cubeCoord x j * r j x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        apply Finset.sum_congr rfl
        intro x _
        cases hx : x i <;> simp [cubeCoord, hx, pow_two]
      · simp only [if_neg h]
        have hi (x : Cube n) :
            cubeCoord (flipAt i x) j * r i (flipAt i x) = cubeCoord x j * r i x := by
          rw [cp_other i j x (Ne.symm h), hr]
        have hj (x : Cube n) : vcSlope (r j) i (flipAt j x) = vcSlope (r j) i x := by
          unfold vcSlope
          rw [cp_other j i x h, cp_comm i j x h, hr j x, hr j (flipAt i x)]
        calc
          _ = ∑ x : Cube n, cubeCoord x i * (cubeCoord x j * r i x) * r j x := by
            apply Finset.sum_congr rfl
            intro x _
            ring
          _ = ∑ x : Cube n, (cubeCoord x j * r i x) * vcSlope (r j) i x :=
            cp_parts i (fun x => cubeCoord x j * r i x) (r j) hi
          _ = ∑ x : Cube n, cubeCoord x j * vcSlope (r j) i x * r i x := by
            apply Finset.sum_congr rfl
            intro x _
            ring
          _ = ∑ x : Cube n, vcSlope (r j) i x * vcSlope (r i) j x :=
            cp_parts j (vcSlope (r j) i) (r i) hj
          _ = _ := by
            apply Finset.sum_congr rfl
            intro x _
            exact mul_comm _ _

/-- An edge field need only agree with the threshold orientation on sensitive
edges. Its error there is charged linearly, while its cost on the entire cube
is controlled by signed products of mixed slopes on two-dimensional faces. -/
theorem sensitive_edge_completion_bound {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, (f x)^2 = 1)
    (r : Fin n → Cube n → ℝ) (hr : ∀ i x, r i (flipAt i x) = r i x)
    (B : ℝ) (hB : 0 ≤ B)
    (hfaces : (∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n,
        if i = j then (r i x)^2 else vcSlope (r i) j x * vcSlope (r j) i x) ≤
          (2 : ℝ)^n * B^2) :
    averageSensitivity f ≤ B +
      (∑ i : Fin n, ∑ x : Cube n,
        ((if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) - r i x * vcSlope f i x)) /
        (2 : ℝ)^n := by
  classical
  let W (x : Cube n) := ∑ i : Fin n, cubeCoord x i * r i x
  have hN : 0 < (2 : ℝ)^n := by positivity
  have hc : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by
    simp [Cube, Fintype.card_fun]
  have hvar : (∑ x : Cube n, (W x)^2) ≤ (2 : ℝ)^n * B^2 :=
    (cp_second_moment r hr).le.trans hfaces
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n)) f W
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc] at hcs
  have hscore : (∑ x : Cube n, f x * W x) ≤ (2 : ℝ)^n * B := by
    by_contra! h
    have ha := mul_self_lt_mul_self (mul_nonneg hN.le hB) h
    have hb := mul_le_mul_of_nonneg_left hvar hN.le
    nlinarith only [ha, hb, hcs]
  have hflux : (∑ i : Fin n, ∑ x : Cube n, r i x * vcSlope f i x) =
      ∑ x : Cube n, f x * W x := by
    calc
      _ = ∑ i : Fin n, ∑ x : Cube n, cubeCoord x i * r i x * f x :=
        Finset.sum_congr rfl fun i _ => (cp_parts i (r i) f (hr i)).symm
      _ = ∑ x : Cube n, ∑ i : Fin n, cubeCoord x i * r i x * f x := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_mul]
        exact mul_comm _ _
  have hind (i : Fin n) :
      (∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        ((sensitiveVertices f i).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hN).2
  rw [add_mul, div_mul_cancel₀ _ hN.ne']
  simp_rw [Finset.sum_sub_distrib, hind]
  rw [hflux]
  linarith only [hscore, mul_comm B ((2 : ℝ)^n)]
```
