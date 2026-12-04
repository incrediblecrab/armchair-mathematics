```lean
/-- A supporting slope need only support the potential at nonnegative vertices.
Its excess over the sensitive-edge count is exactly the sign-change count of
the slope on edges with two nonnegative endpoints. -/
theorem threshold_supporting_flux_exact {n : ℕ} (u : Cube n → ℝ) (i : Fin n)
    (g : Cube n → ℝ)
    (hg : ∀ x, 0 ≤ u x →
      u x - u (flipAt i x) ≤ 2 * cubeCoord x i * g x) :
    ((sensitiveVertices (fun x => thresholdSign (u x)) i).card : ℝ) +
      2 * (∑ x : Cube n, if 0 ≤ u x ∧ 0 ≤ u (flipAt i x) ∧
          thresholdSign (g x) ≠ thresholdSign (g (flipAt i x))
        then (1 : ℝ) else 0) =
      2 * (∑ x : Cube n, if 0 ≤ u x then
        cubeCoord x i * thresholdSign (g x) else 0) := by
  classical
  have oriented (a b v w : ℝ)
      (ha' : 0 ≤ a → a - b ≤ 2 * v)
      (hb' : 0 ≤ b → b - a ≤ -(2 * w)) :
      (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) +
        2 * (if 0 ≤ a ∧ 0 ≤ b ∧ thresholdSign v ≠ thresholdSign w
          then 1 else 0) =
        (if 0 ≤ a then thresholdSign v else 0) +
          (if 0 ≤ b then -thresholdSign w else 0) := by
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
      by_cases hv : 0 ≤ v <;> by_cases hw : 0 ≤ w <;>
      simp [ha, hb] at ha' hb' <;>
      norm_num [thresholdSign, ha, hb, hv, hw] <;> linarith
  have inv (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases h : j = i
    · subst j
      simp [flipAt]
    · simp [flipAt, h]
  let changeBit (x : Cube n) : ℝ :=
    if thresholdSign (u x) ≠ thresholdSign (u (flipAt i x)) then 1 else 0
  let slack (x : Cube n) : ℝ :=
    if 0 ≤ u x ∧ 0 ≤ u (flipAt i x) ∧
      thresholdSign (g x) ≠ thresholdSign (g (flipAt i x)) then 1 else 0
  let flux (x : Cube n) : ℝ :=
    if 0 ≤ u x then cubeCoord x i * thresholdSign (g x) else 0
  have atTrue (x : Cube n) (hx : x i = true) :
      changeBit x + 2 * slack x = flux x + flux (flipAt i x) := by
    have hy : (flipAt i x) i = false := by simp [flipAt, hx]
    have cx : cubeCoord x i = 1 := by simp [cubeCoord, hx]
    have cy : cubeCoord (flipAt i x) i = -1 := by simp [cubeCoord, hy]
    have H := oriented (u x) (u (flipAt i x)) (g x) (g (flipAt i x))
      (by
        intro hu
        have h := hg x hu
        rw [cx] at h
        linarith only [h])
      (by
        intro hu
        have h := hg (flipAt i x) hu
        rw [inv x, cy] at h
        linarith only [h])
    simpa only [changeBit, slack, flux, cx, cy, one_mul, neg_one_mul] using H
  have edge (x : Cube n) :
      changeBit x + 2 * slack x = flux x + flux (flipAt i x) := by
    cases hx : x i with
    | true => exact atTrue x hx
    | false =>
      have hy : (flipAt i x) i = true := by simp [flipAt, hx]
      have H := atTrue (flipAt i x) hy
      have hc : changeBit (flipAt i x) = changeBit x := by
        simp only [changeBit, inv, ne_comm]
      have hs : slack (flipAt i x) = slack x := by
        simp only [slack, inv, ne_comm, and_assoc, and_left_comm, and_comm]
      rw [hc, hs, inv x] at H
      exact H.trans (add_comm _ _)
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, inv, inv⟩
  have hpres : (∑ x : Cube n, flux (flipAt i x)) = ∑ x : Cube n, flux x :=
    e.sum_comp flux
  have hcard : ((sensitiveVertices (fun x => thresholdSign (u x)) i).card : ℝ) =
      ∑ x : Cube n, changeBit x := by
    dsimp only [changeBit]
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  calc
    _ = (∑ x : Cube n, changeBit x) + 2 * (∑ x : Cube n, slack x) := by
      rw [hcard]
    _ = ∑ x : Cube n, (changeBit x + 2 * slack x) := by
      rw [Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ x : Cube n, (flux x + flux (flipAt i x)) :=
      Finset.sum_congr rfl fun x _ => edge x
    _ = _ := by rw [Finset.sum_add_distrib, hpres, two_mul]
```
