```lean
noncomputable def cgSlope {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  if x i then v x - v (flipAt i x) else v (flipAt i x) - v x

noncomputable def cgWitness {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  cubeCoord x i * thresholdSign (cgSlope v i x)

def cgTogether {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i j : Fin n) : Prop :=
  ∃ m ∈ p.support, i ∈ m.support ∧ j ∈ m.support

noncomputable def cgEligible {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : Cube n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    s i = true ∧ ∀ j, s j = true → j ≠ i → cgTogether p i j

theorem cgMem {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : Cube n) (i : Fin n) :
    i ∈ cgEligible p s ↔ s i = true ∧ ∀ j, s j = true → j ≠ i → cgTogether p i j := by
  classical
  simp [cgEligible]

theorem cgEligible_clique {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : Cube n)
    (i : Fin n) (hi : i ∈ cgEligible p s) (j : Fin n) (hj : j ∈ cgEligible p s)
    (hne : i ≠ j) : cgTogether p i j := by
  exact ((cgMem p s i).mp hi).2 j ((cgMem p s j).mp hj).1 hne.symm

noncomputable def cgTerm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ)
    (x : Cube n) : ℝ :=
  p.coeff m * ∏ k ∈ m.support, cubeCoord x k ^ m k

theorem cgVal_sum {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialValue p x = ∑ m ∈ p.support, cgTerm p m x :=
  MvPolynomial.eval_eq (cubeCoord x) p

theorem cgTerm_ignore {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ)
    (j : Fin n) (hj : j ∉ m.support) (x : Cube n) :
    cgTerm p m (flipAt j x) = cgTerm p m x := by
  unfold cgTerm
  apply congrArg (p.coeff m * ·)
  apply Finset.prod_congr rfl
  intro k hk
  have hkj : k ≠ j := fun e => hj (e ▸ hk)
  simp [cubeCoord, flipAt, hkj]

theorem cgFlip_comm {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Cube n) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [flipAt, h, h.symm]
  · by_cases hk' : k = j
    · subst k
      simp [flipAt, h, h.symm]
    · simp [flipAt, hk, hk']

theorem cgNonneighbor {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {i j : Fin n}
    (hji : j ≠ i) (h : ¬ cgTogether p i j) (x : Cube n) :
    cgWitness (polynomialValue p) i (flipAt j x) = cgWitness (polynomialValue p) i x := by
  have hdiff :
      polynomialValue p (flipAt j x) - polynomialValue p (flipAt i (flipAt j x)) =
      polynomialValue p x - polynomialValue p (flipAt i x) := by
    simp only [cgVal_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hi : i ∈ m.support
    · have hj : j ∉ m.support := fun hj => h ⟨m, hm, hi, hj⟩
      rw [cgFlip_comm hji]
      simp only [cgTerm_ignore p m j hj]
    · simp only [cgTerm_ignore p m i hi, sub_self]
  have hrev :
      polynomialValue p (flipAt i (flipAt j x)) - polynomialValue p (flipAt j x) =
      polynomialValue p (flipAt i x) - polynomialValue p x := by linarith only [hdiff]
  have hbit : flipAt j x i = x i := by simp [flipAt, hji.symm]
  simp only [cgWitness, cubeCoord, cgSlope, hbit, hdiff, hrev]

theorem cgCount {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    (∑ x : Cube n, if f x ≠ f (flipAt i x) then (2 : ℝ) else 0) =
      2 * ((sensitiveVertices f i).card : ℝ) := by
  classical
  calc
    _ = ∑ x ∈ sensitiveVertices f i, (2 : ℝ) := by
      unfold sensitiveVertices
      rw [Finset.sum_filter]
    _ = _ := by simp [mul_comm]

theorem cgMaskedCS {α β : Type*} [Fintype α] [Fintype β]
    (e : β → Finset α) (a : α → β → ℝ) (b : β → ℝ)
    (hz : ∀ i s, i ∉ e s → a i s = 0)
    (hnorm : ∀ i, ∑ s, (a i s)^2 = 1) :
    (∑ i, ∑ s, a i s * b s)^2 ≤
      (Fintype.card α : ℝ) * ∑ s, ((e s).card : ℝ) * (b s)^2 := by
  classical
  let w (u : α × β) := a u.1 u.2
  let v (u : α × β) := if u.1 ∈ e u.2 then b u.2 else 0
  have hflux : (∑ u, w u * v u) = ∑ i, ∑ s, a i s * b s := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro s _
    by_cases he : i ∈ e s
    · simp [w, v, he]
    · simp [w, v, he, hz i s he]
  have hw : (∑ u, (w u)^2) = (Fintype.card α : ℝ) := by
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ s, (a i s)^2) = _
    simp [hnorm]
  have hv : (∑ u, (v u)^2) = ∑ s, ((e s).card : ℝ) * (b s)^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    change (∑ i : α, (if i ∈ e s then b s else 0)^2) = _
    have same : ((Finset.univ : Finset α).filter (· ∈ e s)) = e s := by ext i; simp
    calc
      _ = ∑ i ∈ (Finset.univ : Finset α).filter (· ∈ e s), (b s)^2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases he : i ∈ e s <;> simp [he]
      _ = _ := by rw [same]; simp
  simpa only [hflux, hw, hv] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v

#check sq_le_sq₀
#check Real.sq_sqrt
```
