```lean
def cgTogether {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i j : Fin n) : Prop :=
  ∃ m ∈ p.support, i ∈ m.support ∧ j ∈ m.support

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

theorem cgFace_forces {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n)
    {i j : Fin n} (hne : i ≠ j)
    (h0 : polynomialThreshold p x = 1)
    (hij : polynomialThreshold p (flipAt i (flipAt j x)) = 1)
    (hi : polynomialThreshold p (flipAt i x) = -1)
    (hj : polynomialThreshold p (flipAt j x) = -1) : cgTogether p i j := by
  by_contra h
  have hdiff :
      polynomialValue p (flipAt j x) - polynomialValue p (flipAt i (flipAt j x)) =
      polynomialValue p x - polynomialValue p (flipAt i x) := by
    simp only [cgVal_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hit : i ∈ m.support
    · have hmiss : j ∉ m.support := fun hjm => h ⟨m, hm, hit, hjm⟩
      rw [cgFlip_comm hne.symm]
      simp only [cgTerm_ignore p m j hmiss]
    · simp only [cgTerm_ignore p m i hit, sub_self]
  have pos (a : ℝ) (ha : thresholdSign a = 1) : 0 ≤ a := by
    by_contra hn
    norm_num [thresholdSign, hn] at ha
  have neg (a : ℝ) (ha : thresholdSign a = -1) : a < 0 := by
    by_contra! hn
    norm_num [thresholdSign, hn] at ha
  unfold polynomialThreshold at h0 hij hi hj
  linarith only [hdiff, pos _ h0, pos _ hij, neg _ hi, neg _ hj]

def cgOnes {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

def cgLayer {n : ℕ} (r : ℕ) (x : Cube n) : ℝ :=
  if (cgOnes x).card = r then -1 else 1

theorem cgOnes_card_up {n : ℕ} (x : Cube n) (i : Fin n) (hi : x i = false) :
    (cgOnes (flipAt i x)).card = (cgOnes x).card + 1 := by
  have he : cgOnes (flipAt i x) = insert i (cgOnes x) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [cgOnes, flipAt, hi]
    · simp [cgOnes, flipAt, hj]
  have hnot : i ∉ cgOnes x := by simp [cgOnes, hi]
  simp [he, hnot]

theorem cgLayer_forces_complete (m : ℕ) (p : MvPolynomial (Fin (2*m+2)) ℝ)
    (hlab : polynomialThreshold p = cgLayer (m+1)) (i j : Fin (2*m+2)) (hne : i ≠ j) :
    cgTogether p i j := by
  classical
  let rest : Finset (Fin (2*m+2)) := (Finset.univ.erase i).erase j
  have hjr : j ∈ (Finset.univ : Finset (Fin (2*m+2))).erase i := by simp [hne.symm]
  have hr : m ≤ rest.card := by
    dsimp only [rest]
    rw [Finset.card_erase_of_mem hjr, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hr
  have hni : i ∉ t := by
    intro hii
    simpa [rest] using ht hii
  have hnj : j ∉ t := by
    intro hjj
    simpa [rest] using ht hjj
  let x : Cube (2*m+2) := fun k => decide (k ∈ t)
  have hxi : x i = false := by simp [x, hni]
  have hxj : x j = false := by simp [x, hnj]
  have hxij : flipAt j x i = false := by simp [flipAt, hne, hxi]
  have hon : cgOnes x = t := by ext k; simp [cgOnes, x]
  have c0 : (cgOnes x).card = m := by rw [hon, hcard]
  have ci : (cgOnes (flipAt i x)).card = m+1 := by rw [cgOnes_card_up x i hxi, c0]
  have cj : (cgOnes (flipAt j x)).card = m+1 := by rw [cgOnes_card_up x j hxj, c0]
  have cij : (cgOnes (flipAt i (flipAt j x))).card = m+2 := by
    rw [cgOnes_card_up _ i hxij, cj]
  apply cgFace_forces p x hne
  · simp [hlab, cgLayer, c0]
  · simp [hlab, cgLayer, cij, show m+2 ≠ m+1 by omega]
  · simp [hlab, cgLayer, ci]
  · simp [hlab, cgLayer, cj]

def cgOnesEquiv (n : ℕ) : Cube n ≃ Finset (Fin n) where
  toFun := cgOnes
  invFun := fun s k => decide (k ∈ s)
  left_inv := by
    intro x
    funext j
    cases h : x j <;> simp [cgOnes, h]
  right_inv := by
    intro s
    ext j
    simp [cgOnes]

theorem cgLayerCount (n r : ℕ) :
    (∑ x : Cube n, if (cgOnes x).card = r then (1 : ℝ) else 0) = (n.choose r : ℝ) := by
  classical
  have he := (cgOnesEquiv n).sum_comp (fun s => if s.card = r then (1 : ℝ) else 0)
  change (∑ x : Cube n, if (cgOnes x).card = r then (1 : ℝ) else 0) =
    ∑ s : Finset (Fin n), if s.card = r then (1 : ℝ) else 0 at he
  have hs : (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = r) =
      (Finset.univ : Finset (Fin n)).powersetCard r := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [he]
  calc
    _ = ∑ _s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = r),
        (1 : ℝ) := by rw [Finset.sum_filter]
    _ = _ := by rw [hs]; simp [Finset.card_powersetCard]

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

theorem cgOnes_card_ne {n : ℕ} (x : Cube n) (i : Fin n) :
    (cgOnes (flipAt i x)).card ≠ (cgOnes x).card := by
  cases h : x i with
  | false => rw [cgOnes_card_up x i h]; omega
  | true =>
    have hz : (flipAt i x) i = false := by simp [flipAt, h]
    have he := cgOnes_card_up (flipAt i x) i hz
    rw [cgFlipFlip] at he
    omega

theorem cgLayer_influence (n r : ℕ) :
    averageSensitivity (cgLayer (n := n) r) = (n : ℝ) * (2 * (n.choose r : ℝ) / (2 : ℝ)^n) := by
  classical
  let u (x : Cube n) := if (cgOnes x).card = r then (1 : ℝ) else 0
  let f : Cube n → ℝ := cgLayer r
  have hc : (∑ x, u x) = (n.choose r : ℝ) := cgLayerCount n r
  have per (i : Fin n) : ((sensitiveVertices f i).card : ℝ) = 2 * (n.choose r : ℝ) := by
    have hpair (x : Cube n) : (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        u x + u (flipAt i x) := by
      by_cases hx : (cgOnes x).card = r
      · have hy : (cgOnes (flipAt i x)).card ≠ r :=
          fun e => cgOnes_card_ne x i (e.trans hx.symm)
        norm_num [f, cgLayer, u, hx, hy]
      · by_cases hy : (cgOnes (flipAt i x)).card = r <;> norm_num [f, cgLayer, u, hx, hy]
    have hre := (cgFlip i).sum_comp u
    change (∑ x, u (flipAt i x)) = ∑ x, u x at hre
    calc
      _ = ∑ _x ∈ sensitiveVertices f i, (1 : ℝ) := by simp
      _ = ∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0 := by
        unfold sensitiveVertices
        rw [Finset.sum_filter]
      _ = (∑ x, u x) + ∑ x, u (flipAt i x) := by simp_rw [hpair]; rw [Finset.sum_add_distrib]
      _ = _ := by rw [hre, hc, two_mul]
  change (∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n) = _
  simp [per]

theorem cgCentralLayer_sq_lower (m : ℕ) :
    4 * (m : ℝ) ≤ (averageSensitivity (cgLayer (n := 2*m) m))^2 := by
  have hp : (2 : ℝ)^(2*m) = (4 : ℝ)^m := by rw [pow_mul]; norm_num
  have hi : averageSensitivity (cgLayer (n := 2*m) m) = 4*(m : ℝ)*blockCentral m := by
    rw [cgLayer_influence, blockCentral_eq_mass, hp]
    push_cast
    ring
  rw [hi]
  by_cases h : m = 0
  · simp [h]
  · have hl := (blockCentral_bounds m).2 (Nat.pos_of_ne_zero h)
    have hm : 0 ≤ 4*(m : ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hl hm]
```
