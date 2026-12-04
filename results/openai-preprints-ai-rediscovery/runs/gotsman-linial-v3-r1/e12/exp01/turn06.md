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

theorem cgCount {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    (∑ x : Cube n, if f x ≠ f (flipAt i x) then (2 : ℝ) else 0) =
      2 * ((sensitiveVertices f i).card : ℝ) := by
  classical
  calc
    _ = ∑ x ∈ sensitiveVertices f i, (2 : ℝ) := by
      unfold sensitiveVertices
      rw [Finset.sum_filter]
    _ = _ := by simp [mul_comm]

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
    _ = _ := cgCount f i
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

theorem cgHat_supported {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (s : Cube n)
    (hn : i ∉ cgEligible p s) : cgHat (cgWitness (polynomialValue p) i) s = 0 := by
  classical
  by_cases hi : s i = true
  · have h : ¬ ∀ j, s j = true → j ≠ i → cgTogether p i j :=
      fun hall => hn ((cgMem p s i).mpr ⟨hi, hall⟩)
    push_neg at h
    obtain ⟨j, hjs, hji, hj⟩ := h
    apply cgHat_cancel _ _ j
    intro x
    rw [cgNonneighbor p hji hj, cgChar_flip]
    simp [hjs]
  · apply cgHat_cancel _ _ i
    intro x
    simp [cgWitness_flip, cgChar_flip, hi]

theorem cgHat_norm {n : ℕ} (f : Cube n → ℝ) (h : ∀ x, f x * f x = 1) :
    ∑ s, (cgHat f s)^2 = 1 := by
  simp [pow_two, cgParseval, h, Cube, Fintype.card_pi]

theorem cgSign_unit (a : ℝ) : thresholdSign a * thresholdSign a = 1 := by
  unfold thresholdSign
  split <;> norm_num

theorem cgWitness_unit {n : ℕ} (v : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    cgWitness v i x * cgWitness v i x = 1 := by
  cases h : x i <;> simp [cgWitness, cubeCoord, h, cgSign_unit]

theorem cgWeighted {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (averageSensitivity (polynomialThreshold p))^2 ≤
      (n : ℝ) * ∑ s : Cube n, ((cgEligible p s).card : ℝ) *
        (cgHat (polynomialThreshold p) s)^2 := by
  let v : Cube n → ℝ := polynomialValue p
  let f : Cube n → ℝ := fun x => thresholdSign (v x)
  have hf : averageSensitivity f = ∑ i : Fin n, ∑ s : Cube n,
      cgHat (cgWitness v i) s * cgHat f s := cgFlux v
  have hm := cgMaskedCS (cgEligible p) (fun i => cgHat (cgWitness v i))
    (cgHat f) (cgHat_supported p) (fun i => cgHat_norm _ (cgWitness_unit v i))
  rw [Fintype.card_fin] at hm
  change (averageSensitivity f)^2 ≤
    (n : ℝ) * ∑ s : Cube n, ((cgEligible p s).card : ℝ) * (cgHat f s)^2
  rw [hf]
  exact hm

def cgCliqueBound {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (w : ℕ) : Prop :=
  ∀ t : Finset (Fin n), (∀ i ∈ t, ∀ j ∈ t, i ≠ j → cgTogether p i j) → t.card ≤ w

theorem cgClique_sq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (w : ℕ)
    (hw : cgCliqueBound p w) :
    (averageSensitivity (polynomialThreshold p))^2 ≤ (n : ℝ) * (w : ℝ) := by
  have hk (s : Cube n) : ((cgEligible p s).card : ℝ) ≤ (w : ℝ) := by
    exact_mod_cast hw _ (cgEligible_clique p s)
  calc
    _ ≤ _ := cgWeighted p
    _ ≤ (n : ℝ) * ∑ s : Cube n, (w : ℝ) * (cgHat (polynomialThreshold p) s)^2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hk s) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, cgHat_norm (polynomialThreshold p)
        (fun x => cgSign_unit (polynomialValue p x)), mul_one]

theorem cgThreshold_bound_of_cliques {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (hw : cgCliqueBound p (d^2)) :
    averageSensitivity (polynomialThreshold p) ≤ (d : ℝ) * Real.sqrt (n : ℝ) := by
  have hI : 0 ≤ averageSensitivity (polynomialThreshold p) := by
    unfold averageSensitivity
    positivity
  apply (sq_le_sq₀ hI (by positivity : 0 ≤ (d : ℝ) * Real.sqrt (n : ℝ))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm ((d : ℝ)^2)]
  simpa only [Nat.cast_pow] using cgClique_sq p (d^2) hw

theorem cgHat_flipFun {n : ℕ} (f : Cube n → ℝ) (i : Fin n) (s : Cube n) :
    cgHat (fun x => f (flipAt i x)) s =
      (if s i then (-1 : ℝ) else 1) * cgHat f s := by
  have he := (cgFlip i).sum_comp (fun x => f (flipAt i x) * cgChar s x)
  change (∑ x, f (flipAt i (flipAt i x)) * cgChar s (flipAt i x)) =
    ∑ x, f (flipAt i x) * cgChar s x at he
  simp only [cgFlipFlip, cgChar_flip] at he
  have ht : (∑ x, f (flipAt i x) * cgChar s x) =
      (if s i then (-1 : ℝ) else 1) * ∑ x, f x * cgChar s x := by
    rw [← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  unfold cgHat
  rw [ht]
  ring

theorem cgCoordinate_mass {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (i : Fin n) :
    (∑ s : Cube n, if s i then (cgHat f s)^2 else 0) =
      ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n := by
  have hu (x : Cube n) : f x * f x = 1 := by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  have step (s : Cube n) : (cgHat f s)^2 - cgHat f s * cgHat (fun x => f (flipAt i x)) s =
      2 * (if s i then (cgHat f s)^2 else 0) := by
    rw [cgHat_flipFun]
    cases h : s i <;> simp <;> ring
  have both : 2 * (∑ s : Cube n, if s i then (cgHat f s)^2 else 0) =
      1 - ((2 : ℝ)^n)⁻¹ * ∑ x, f (flipAt i x) * f x := calc
    _ = ∑ s, ((cgHat f s)^2 - cgHat f s * cgHat (fun x => f (flipAt i x)) s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => (step s).symm
    _ = _ := by rw [Finset.sum_sub_distrib, cgHat_norm f hu, cgParseval]
  have count : (∑ x : Cube n, (1 - f (flipAt i x) * f x)) =
      2 * ((sensitiveVertices f i).card : ℝ) := by
    rw [← cgCount f i]
    apply Finset.sum_congr rfl
    intro x _
    rcases hf x with hx | hx <;> rcases hf (flipAt i x) with hy | hy <;> norm_num [hx, hy]
  have hc : (∑ _x : Cube n, (1 : ℝ)) = (2 : ℝ)^n := by simp [Cube, Fintype.card_pi]
  rw [Finset.sum_sub_distrib, hc] at count
  have hn : (2 : ℝ)^n ≠ 0 := by positivity
  field_simp [hn] at both ⊢
  nlinarith only [both, count]

theorem cgComplete_mass {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (h : ∀ i j, i ≠ j → cgTogether p i j) :
    (∑ s : Cube n, ((cgEligible p s).card : ℝ) * (cgHat (polynomialThreshold p) s)^2) =
      averageSensitivity (polynomialThreshold p) := by
  classical
  let f := polynomialThreshold p
  have hf (x : Cube n) : f x = 1 ∨ f x = -1 := by
    change thresholdSign (polynomialValue p x) = 1 ∨ thresholdSign (polynomialValue p x) = -1
    unfold thresholdSign
    split <;> simp
  have he (s : Cube n) :
      cgEligible p s = Finset.univ.filter (fun i => s i = true) := by
    ext i
    rw [cgMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.left, fun hi => ⟨hi, fun j _ hji => h i j hji.symm⟩⟩
  have hs (s : Cube n) : ((cgEligible p s).card : ℝ) * (cgHat f s)^2 =
      ∑ i : Fin n, if s i then (cgHat f s)^2 else 0 := calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => s i = true), (cgHat f s)^2 := by rw [he]; simp
    _ = _ := by rw [Finset.sum_filter]
  change (∑ s : Cube n, ((cgEligible p s).card : ℝ) * (cgHat f s)^2) = averageSensitivity f
  simp_rw [hs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => cgCoordinate_mass f hf i
```
