```lean
noncomputable def aaCount {A : Type*} [Fintype A] (q : A → Prop) : ℕ := by
  classical
  exact ∑ x : A, if q x then 1 else 0

theorem aaCount_mono {A : Type*} [Fintype A] {q q' : A → Prop}
    (h : ∀ x, q x → q' x) : aaCount q ≤ aaCount q' := by
  classical
  unfold aaCount
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : q x
  · simp [hx, h x hx]
  · simp [hx]

noncomputable def aaSum {k : ℕ} (x : Cube k) : ℝ := ∑ i, cubeCoord x i

theorem aaSum_opp {k : ℕ} (x : Cube k) : aaSum (aaOpp k x) = -aaSum x := by
  have h (i : Fin k) : cubeCoord (aaOpp k x) i = -cubeCoord x i := by
    change (if !(x i) then (1 : ℝ) else -1) = -(if x i then 1 else -1)
    cases x i <;> norm_num
  simp [aaSum, h, Finset.sum_neg_distrib]

noncomputable def aaBand {k : ℕ} (u r : ℝ) (x : Cube k) : ℝ :=
  thresholdSign ((u + aaSum x)^2 - r^2)

theorem aaBand_inner {k : ℕ} {u r : ℝ} {x : Cube k}
    (h : |u| + |aaSum x| < r) : aaBand u r x = -1 := by
  have hl := lt_of_le_of_lt (abs_add_le u (aaSum x)) h
  have hs := mul_self_lt_mul_self (abs_nonneg (u + aaSum x)) hl
  have hn : ¬ 0 ≤ (u + aaSum x)^2 - r^2 := by
    nlinarith [sq_abs (u + aaSum x)]
  simp [aaBand, thresholdSign, hn]

theorem aaBand_outer {k : ℕ} {u r : ℝ} {x : Cube k} (hr : 0 ≤ r)
    (h : r + |u| ≤ |aaSum x|) : aaBand u r x = 1 := by
  have ht : |aaSum x| ≤ |u + aaSum x| + |u| := by
    have H := abs_add_le (u + aaSum x) (-u)
    simpa only [add_neg_cancel_comm, abs_neg] using H
  have hl : r ≤ |u + aaSum x| := by linarith
  have hs := mul_self_le_mul_self hr hl
  have hp : 0 ≤ (u + aaSum x)^2 - r^2 := by
    nlinarith [sq_abs (u + aaSum x)]
  simp [aaBand, thresholdSign, hp]

theorem aa_band_obstruction {k : ℕ} (u r b : ℝ) (hr : 0 ≤ r) (a : Fin k → ℝ) :
    min (aaCount (fun x : Cube k => |u| + |aaSum x| < r))
        (aaCount (fun x : Cube k => r + |u| ≤ |aaSum x|)) ≤
      2 * aaErrors (aaBand u r)
        (fun x : Cube k => thresholdSign (b + ∑ i, a i * cubeCoord x i)) := by
  apply le_trans _ (aa_affine_obstruction (aaBand u r : Cube k → ℝ) b a)
  apply min_le_min
  · change aaCount _ ≤ aaCount _
    apply aaCount_mono
    intro x hx
    exact ⟨aaBand_inner hx, aaBand_inner (by simpa only [aaSum_opp, abs_neg] using hx)⟩
  · change aaCount _ ≤ aaCount _
    apply aaCount_mono
    intro x hx
    exact ⟨aaBand_outer hr hx, aaBand_outer hr (by simpa only [aaSum_opp, abs_neg] using hx)⟩
```
