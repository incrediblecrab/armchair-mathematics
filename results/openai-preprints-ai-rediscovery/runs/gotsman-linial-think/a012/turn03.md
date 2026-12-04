```lean
section
set_option maxHeartbeats 2000000

noncomputable def oeWeight {n : ℕ} (x : Cube n) : ℝ :=
  ∑ i : Fin n, cubeCoord x i

noncomputable def oeMultiplicity {n : ℕ} (A : Finset (Cube n))
    (e : Cube n → Cube n) (z : Cube n) : ℝ := by
  classical
  exact ((A.filter fun x => e x = z).card : ℝ)

private theorem oe_fibers {n : ℕ} (A : Finset (Cube n)) (e : Cube n → Cube n)
    (g : Cube n → ℝ) :
    (∑ x ∈ A, g (e x)) = ∑ z, oeMultiplicity A e z * g z := by
  classical
  calc
    _ = ∑ x ∈ A, ∑ z : Cube n, if e x = z then g z else 0 := by simp
    _ = ∑ z : Cube n, ∑ x ∈ A, if e x = z then g z else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_filter]
      simp [oeMultiplicity, nsmul_eq_mul]

private theorem oe_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

-- Only the encoding on A matters. Boundary edges must receive a plus
-- at their endpoint in A; internal edges need a plus at either endpoint.
theorem outwardEncodingFlux {n : ℕ} (A : Finset (Cube n)) (e : Cube n → Cube n)
    (hboundary : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true)
    (hinternal : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true) :
    averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1) ≤
      2 * (∑ x ∈ A, oeWeight (e x)) / (2 : ℝ)^n := by
  classical
  let f (x : Cube n) : ℝ := if x ∈ A then 1 else -1
  let F (i : Fin n) (x : Cube n) : ℝ := if x ∈ A then cubeCoord (e x) i else 0
  have edge (i : Fin n) : ((sensitiveVertices f i).card : ℝ) ≤
      2 * ∑ x : Cube n, F i x := by
    let D (x : Cube n) : ℝ := if f x ≠ f (flipAt i x) then 1 else 0
    have pair (x : Cube n) : D x + D (flipAt i x) ≤ 2 * (F i x + F i (flipAt i x)) := by
      by_cases hx : x ∈ A
      · by_cases hy : flipAt i x ∈ A
        · rcases hinternal x hx i hy with h | h
          · cases h' : e (flipAt i x) i <;>
              norm_num [D, F, f, cubeCoord, oe_back, hx, hy, h, h']
          · cases h' : e x i <;>
              norm_num [D, F, f, cubeCoord, oe_back, hx, hy, h, h']
        · norm_num [D, F, f, cubeCoord, oe_back, hx, hy, hboundary x hx i hy]
      · by_cases hy : flipAt i x ∈ A
        · have hb := hboundary (flipAt i x) hy i (by simpa only [oe_back] using hx)
          norm_num [D, F, f, cubeCoord, oe_back, hx, hy, hb]
        · norm_num [D, F, f, oe_back, hx, hy]
    let E : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, oe_back i, oe_back i⟩
    have hd : (∑ x, D (flipAt i x)) = ∑ x, D x := E.sum_comp D
    have hf : (∑ x, F i (flipAt i x)) = ∑ x, F i x := E.sum_comp (F i)
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => pair x)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, hd, hf] at h
    have hc : (∑ x, D x) = ((sensitiveVertices f i).card : ℝ) := by
      dsimp only [D]
      rw [← Finset.sum_filter]
      simp [sensitiveVertices]
    linarith only [h, hc]
  have hsum : (∑ i, ∑ x : Cube n, F i x) = ∑ x ∈ A, oeWeight (e x) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ x : Cube n, if x ∈ A then oeWeight (e x) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ A <;> simp [F, hx, oeWeight]
      _ = _ := by rw [← Finset.sum_filter]; simp
  change averageSensitivity f ≤ _
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => edge i)
  simpa only [← Finset.mul_sum, hsum] using he

private theorem oe_partition (t : ℝ) (n : ℕ) :
    (∑ x : Cube n, Real.exp (t * oeWeight x)) = (Real.exp t + Real.exp (-t))^n := by
  classical
  induction n with
  | zero => simp [oeWeight]
  | succ n ih =>
    have step (b : Bool) (x : Cube n) :
        oeWeight (Fin.cons b x) = (if b then 1 else -1) + oeWeight x := by
      simp only [oeWeight, Fin.sum_univ_succ, cubeCoord, Fin.cons_zero, Fin.cons_succ]
    rw [← (blockSplitCube n).sum_comp (fun x : Cube (n+1) => Real.exp (t * oeWeight x)),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [blockSplitCube, Equiv.coe_fn_mk, step, Bool.false_eq_true, if_false, if_true,
      mul_add, mul_one, mul_neg, Real.exp_add, ← Finset.mul_sum, ih, pow_succ]
    ring

private theorem oe_entropy_atom (m a : ℝ) (hm : 0 ≤ m) :
    m * a ≤ m * Real.log m - m + Real.exp a := by
  by_cases h : m = 0
  · simpa [h] using (Real.exp_pos a).le
  · have hp : 0 < m := lt_of_le_of_ne hm (Ne.symm h)
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - Real.log m)) hm
    rw [Real.exp_sub, Real.exp_log hp, div_mul_cancel₀ _ h] at he
    linarith only [he]

-- With ρ = |A|/2^n, optimizing L gives the entropy deficit of the
-- conditional output law e(X) | X ∈ A, not the log of its largest fiber.
theorem outwardEncodingEntropy {n : ℕ} (A : Finset (Cube n)) (e : Cube n → Cube n)
    (hboundary : ∀ x ∈ A, ∀ i, flipAt i x ∉ A → e x i = true)
    (hinternal : ∀ x ∈ A, ∀ i, flipAt i x ∈ A → e x i = true ∨ e (flipAt i x) i = true)
    (t L : ℝ) (ht : 0 ≤ t) :
    t * averageSensitivity (fun x => if x ∈ A then (1 : ℝ) else -1) ≤
      2 * (((∑ z : Cube n, oeMultiplicity A e z * Real.log (oeMultiplicity A e z)) +
        (A.card : ℝ) * (L-1)) / (2 : ℝ)^n +
        Real.exp (-L) * ((Real.exp t + Real.exp (-t))/2)^n) := by
  classical
  let m := oeMultiplicity A e
  have hm (z) : 0 ≤ m z := by
    dsimp [m, oeMultiplicity]
    positivity
  have hmass : (∑ z, m z) = (A.card : ℝ) := by
    simpa [m] using (oe_fibers A e (fun _ => (1 : ℝ))).symm
  have hweight : (∑ z, m z * oeWeight z) = ∑ x ∈ A, oeWeight (e x) :=
    (oe_fibers A e oeWeight).symm
  have hpoint (z : Cube n) :
      t * (m z * oeWeight z) ≤ m z * Real.log (m z) + m z * (L-1) +
        Real.exp (-L) * Real.exp (t * oeWeight z) := by
    have h := oe_entropy_atom (m z) (t * oeWeight z - L) (hm z)
    rw [sub_eq_add_neg, Real.exp_add] at h
    linarith only [h]
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun z _ => hpoint z)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hmass, hweight, oe_partition] at H
  have I := mul_le_mul_of_nonneg_left (outwardEncodingFlux A e hboundary hinternal) ht
  have hden : 0 < (2 : ℝ)^n := by positivity
  apply I.trans
  rw [div_pow]
  apply (le_div_iff₀ hden).2 at * <;> skip
```

