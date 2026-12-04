```lean
noncomputable def wtChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, cubeCoord x i

noncomputable def wtCoeff {n : ℕ} (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Cube n, g x * wtChar S x) / (2 : ℝ)^n

noncomputable def wtTail {n : ℕ} (g : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset (Fin n), if k ≤ S.card then (wtCoeff g S)^2 else 0

theorem wtKernel {n : ℕ} (x y : Cube n) :
    (∑ S : Finset (Fin n), wtChar S x * wtChar S y) =
      if x = y then (2 : ℝ)^n else 0 := by
  classical
  have hexpand :
      (∏ i : Fin n, (1 + cubeCoord x i * cubeCoord y i)) =
      ∑ S : Finset (Fin n), wtChar S x * wtChar S y := by
    rw [Finset.prod_one_add,
      show (Finset.univ : Finset (Fin n)).powerset = Finset.univ by ext; simp]
    simp only [wtChar, Finset.prod_mul_distrib]
  rw [← hexpand]
  by_cases h : x = y
  · subst y
    have hh (i : Fin n) : 1 + cubeCoord x i * cubeCoord x i = 2 := by
      cases hi : x i <;> norm_num [cubeCoord, hi]
    simp_rw [hh]
    simp
  · rw [if_neg h]
    have hn : ∃ i, x i ≠ y i := by
      by_contra! heq
      exact h (funext heq)
    obtain ⟨i,hi⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [cubeCoord]

theorem wtInvert {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    (∑ S : Finset (Fin n), wtCoeff g S * wtChar S x) = g x := by
  classical
  have step (S : Finset (Fin n)) :
      wtCoeff g S * wtChar S x =
      (∑ y : Cube n, g y * (wtChar S x * wtChar S y)) / (2 : ℝ)^n := by
    rw [wtCoeff, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp_rw [step]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, wtKernel]
  simp [mul_ite]

theorem wtChar_flip {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : Cube n) :
    wtChar S (flipAt i x) = if i ∈ S then -wtChar S x else wtChar S x := by
  classical
  have coord (j : Fin n) : cubeCoord (flipAt i x) j =
      (if j = i then (-1 : ℝ) else 1) * cubeCoord x j := by
    by_cases h : j = i
    · subst j
      cases hi : x i <;> simp [cubeCoord, flipAt, hi]
    · simp [cubeCoord, flipAt, h]
  have coeff : (∏ j ∈ S, if j = i then (-1 : ℝ) else 1) =
      if i ∈ S then -1 else 1 := by
    by_cases h : i ∈ S
    · rw [if_pos h, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · exact fun hn => (hn h).elim
    · rw [if_neg h]
      apply Finset.prod_eq_one
      intro j hj
      have hji : j ≠ i := fun he => h (he ▸ hj)
      simp [hji]
  simp only [wtChar, coord, Finset.prod_mul_distrib, coeff]
  split <;> simp

theorem wtEdge {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (i : Fin n) :
    ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n =
      ∑ S : Finset (Fin n), if i ∈ S then (wtCoeff f S)^2 else 0 := by
  classical
  have loc (x : Cube n) :
      (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        f x * ((f x - f (flipAt i x))/2) := by
    rcases hf x with h | h <;> rcases hf (flipAt i x) with t | t <;> rw [h,t] <;> norm_num
  have der (x : Cube n) :
      (f x - f (flipAt i x))/2 =
        ∑ S : Finset (Fin n), if i ∈ S then wtCoeff f S * wtChar S x else 0 := by
    conv_lhs => rw [← wtInvert f x, ← wtInvert f (flipAt i x)]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    rw [wtChar_flip]
    by_cases h : i ∈ S <;> simp [h] <;> ring
  have cnt : ((sensitiveVertices f i).card : ℝ) =
      ∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  rw [cnt]
  simp_rw [loc, der, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : i ∈ S
  · simp only [if_pos h]
    calc
      _ = (wtCoeff f S * ∑ x : Cube n, f x * wtChar S x) / (2 : ℝ)^n := by
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [mul_div_assoc, sq]; rfl
  · simp [h]

theorem wtInfluenceTails {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    averageSensitivity f = ∑ j ∈ Finset.range n, wtTail f (j+1) := by
  classical
  have edges (S : Finset (Fin n)) :
      (∑ i : Fin n, if i ∈ S then (wtCoeff f S)^2 else 0) =
        (S.card : ℝ) * (wtCoeff f S)^2 := by
    rw [← Finset.sum_filter]
    simp
  have layers (S : Finset (Fin n)) :
      (∑ j ∈ Finset.range n, if j+1 ≤ S.card then (wtCoeff f S)^2 else 0) =
        (S.card : ℝ) * (wtCoeff f S)^2 := by
    rw [← Finset.sum_filter]
    have hcard : S.card ≤ n := by simpa using S.card_le_univ
    have heq : (Finset.range n).filter (fun j => j+1 ≤ S.card) = Finset.range S.card := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp [heq]
  unfold averageSensitivity wtTail
  simp_rw [wtEdge f hf]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range n)]
  simp_rw [edges, layers]
```
