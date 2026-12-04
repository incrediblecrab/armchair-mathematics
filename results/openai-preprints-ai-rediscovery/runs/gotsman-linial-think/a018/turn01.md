```lean
noncomputable section

-- u predicts the endpoint label, with opposite predictions at the two ends
-- of each i-edge. Only mistakes on sensitive edges are charged.
def pivotalCredit {n : ℕ} (f u : Cube n → ℝ) (i : Fin n) : ℝ := by
  classical
  exact ((sensitiveVertices f i).card : ℝ) / 2^n -
    2 * ((((sensitiveVertices f i).filter fun x => f x ≠ u x).card : ℝ) / 2^n)

private def pcIP {n : ℕ} (f g : Cube n → ℝ) : ℝ :=
  (∑ x, f x * g x) / 2^n

private def pcBit (a b : Bool) : ℝ := if a && b then -1 else 1

private def pcChar {n : ℕ} (s x : Cube n) : ℝ :=
  ∏ i, pcBit (s i) (x i)

private def pcHat {n : ℕ} (f : Cube n → ℝ) (s : Cube n) : ℝ :=
  (∑ x, f x * pcChar s x) / 2^n

private theorem pcOnes (n : ℕ) : (∑ _x : Cube n, (1 : ℝ)) = 2^n := by
  simp [Cube, Fintype.card_fun]

private theorem pcSumFlip {n : ℕ} (i : Fin n) (v : Cube n → ℝ) :
    (∑ x, v (flipAt i x)) = ∑ x, v x := by
  have back (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases h : j = i
    · subst j
      simp [flipAt]
    · simp [flipAt, h]
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, back, back⟩
  exact e.sum_comp v

private theorem pcCancel {n : ℕ} (i : Fin n) (v : Cube n → ℝ)
    (h : ∀ x, v (flipAt i x) = -v x) : (∑ x, v x) = 0 := by
  have he := pcSumFlip i v
  simp only [h, Finset.sum_neg_distrib] at he
  linarith only [he]

private theorem pcCount {n : ℕ} (e : Finset (Cube n)) :
    (∑ x : Cube n, if x ∈ e then (1 : ℝ) else 0) = e.card := by
  classical
  have he : Finset.univ.filter (fun x : Cube n => x ∈ e) = e := by
    ext x
    simp
  rw [← Finset.sum_filter, he]
  simp

private theorem pcCreditIP {n : ℕ} (f u : Cube n → ℝ) (i : Fin n)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hu : ∀ x, u x = 1 ∨ u x = -1)
    (ha : ∀ x, u (flipAt i x) = -u x) :
    pivotalCredit f u i = pcIP f u := by
  classical
  let e := sensitiveVertices f i
  let b := e.filter fun x => f x ≠ u x
  let v (x : Cube n) := f x * u x
  have point (x : Cube n) :
      2 * ((if x ∈ e then (1 : ℝ) else 0) -
        2 * (if x ∈ b then 1 else 0)) = v x + v (flipAt i x) := by
    simp only [b, e, sensitiveVertices, Finset.mem_filter, Finset.mem_univ,
      true_and, v, ha]
    rcases hf x with h₁ | h₁ <;>
      rcases hf (flipAt i x) with h₂ | h₂ <;>
      rcases hu x with h₃ | h₃ <;> norm_num [h₁, h₂, h₃]
  have hs : (∑ x : Cube n, 2 * ((if x ∈ e then (1 : ℝ) else 0) -
      2 * (if x ∈ b then 1 else 0))) = ∑ x, (v x + v (flipAt i x)) :=
    Finset.sum_congr rfl fun x _ => point x
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    pcCount, pcSumFlip] at hs
  change (e.card : ℝ) / 2^n - 2 * ((b.card : ℝ) / 2^n) = (∑ x, v x) / 2^n
  have he : (e.card : ℝ) - 2 * b.card = ∑ x, v x := by linarith only [hs]
  rw [← he]
  ring

private theorem pcCharSymm {n : ℕ} (s x : Cube n) : pcChar s x = pcChar x s := by
  unfold pcChar
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> cases x i <;> rfl

private theorem pcCharSq {n : ℕ} (s x : Cube n) : pcChar s x * pcChar s x = 1 := by
  have hb (a b : Bool) : pcBit a b * pcBit a b = 1 := by
    cases a <;> cases b <;> norm_num [pcBit]
  unfold pcChar
  rw [← Finset.prod_mul_distrib]
  simp [hb]

private theorem pcCharFlip {n : ℕ} (s x : Cube n) (j : Fin n) :
    pcChar s (flipAt j x) = (if s j then (-1 : ℝ) else 1) * pcChar s x := by
  classical
  have splitAt (y : Cube n) : pcChar s y = pcBit (s j) (y j) *
      ∏ k ∈ Finset.univ.erase j, pcBit (s k) (y k) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have rest : (∏ k ∈ Finset.univ.erase j, pcBit (s k) (flipAt j x k)) =
      ∏ k ∈ Finset.univ.erase j, pcBit (s k) (x k) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [flipAt, (Finset.mem_erase.mp hk).1]
  rw [splitAt (flipAt j x), splitAt x, rest]
  cases hs : s j <;> cases hx : x j <;> simp [flipAt, pcBit, hs, hx]

private theorem pcKernel {n : ℕ} (x y : Cube n) :
    (∑ s, pcChar s x * pcChar s y) = if x = y then (2 : ℝ)^n else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp only [if_pos rfl, pcCharSq, pcOnes]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra! he
      exact h (funext he)
    apply pcCancel j
    intro s
    change pcChar (flipAt j s) x * pcChar (flipAt j s) y = -(pcChar s x * pcChar s y)
    rw [pcCharSymm (flipAt j s) x, pcCharSymm (flipAt j s) y, pcCharFlip,
      pcCharFlip, pcCharSymm s x, pcCharSymm s y]
    cases hx : x j <;> cases hy : y j <;> simp_all

private theorem pcParseval {n : ℕ} (f g : Cube n → ℝ) :
    (∑ s, pcHat f s * pcHat g s) = pcIP f g := by
  classical
  have expand (s : Cube n) :
      (∑ x, f x * pcChar s x) * (∑ y, g y * pcChar s y) =
      ∑ x, ∑ y, (f x * g y) * (pcChar s x * pcChar s y) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have total : (∑ s, (∑ x, f x * pcChar s x) * (∑ y, g y * pcChar s y)) =
      (∑ x, f x * g x) * (2 : ℝ)^n := by
    simp_rw [expand]
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, pcKernel]
    simp [mul_ite]
  simp only [pcHat, pcIP, div_mul_div_comm, ← Finset.sum_div, total]
  field_simp <;> ring

private theorem pcUnitEnergy {n : ℕ} (g : Cube n → ℝ) (hg : ∀ x, g x = 1 ∨ g x = -1) :
    (∑ s, (pcHat g s)^2) = 1 := by
  have hh (x : Cube n) : g x * g x = 1 := by
    rcases hg x with h | h <;> norm_num [h]
  simp only [pow_two, pcParseval, pcIP, hh, pcOnes]
  exact div_self (by positivity)

private theorem pcHatZero {n : ℕ} {g : Cube n → ℝ} {s : Cube n} (j : Fin n)
    (h : ∀ x, g (flipAt j x) * (if s j then (-1 : ℝ) else 1) = -g x) :
    pcHat g s = 0 := by
  have hz := pcCancel j (fun x => g x * pcChar s x) (by
    intro x
    change g (flipAt j x) * pcChar s (flipAt j x) = -(g x * pcChar s x)
    rw [pcCharFlip, ← mul_assoc, h, neg_mul])
  simp only [pcHat, hz, zero_div]

private theorem pcRestrictedBessel {α : Type*} [Fintype α] (u v : α → ℝ)
    (hv : ∑ z, (v z)^2 = 1) :
    (∑ z, u z * v z)^2 ≤ ∑ z, if v z = 0 then 0 else (u z)^2 := by
  classical
  let r := ∑ z, u z * v z
  have hz (z : α) : 0 ≤ (if v z = 0 then 0 else (u z)^2) -
      (2*r)*(u z*v z) + r^2*(v z)^2 := by
    by_cases h : v z = 0
    · simp [h]
    · rw [if_neg h]
      nlinarith only [sq_nonneg (u z - r * v z)]
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun z _ => hz z)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hv, mul_one] at hs
  change 0 ≤ _ - (2*r)*r + r^2 at hs
  change r^2 ≤ _
  nlinarith only [hs]

-- The squared credits obey every weighted clique bound of the retained
-- neighborhoods. The neighborhoods can be asymmetric and need not contain
-- all polynomial interactions: errors on insensitive edges cost nothing.
theorem pivotalConflictCliqueBound {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (u : Fin n → Cube n → ℝ) (hu : ∀ i x, u i x = 1 ∨ u i x = -1)
    (ha : ∀ i x, u i (flipAt i x) = -u i x)
    (N : Fin n → Finset (Fin n))
    (hlocal : ∀ i j, i ≠ j → j ∉ N i → ∀ x, u i (flipAt j x) = u i x)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (L : ℝ)
    (hL : ∀ T : Finset (Fin n),
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → j ∈ N i) → (∑ i ∈ T, w i) ≤ L) :
    (∑ i, w i * (pivotalCredit f (u i) i)^2) ≤ L := by
  classical
  let F := pcHat f
  let H (i : Fin n) := pcHat (u i)
  let T (s : Cube n) := Finset.univ.filter fun i => H i s ≠ 0
  have active (i : Fin n) (s : Cube n) (hi : H i s ≠ 0) : s i = true := by
    cases h : s i with
    | true => rfl
    | false =>
      exfalso
      apply hi
      apply pcHatZero i
      intro x
      simp [h, ha]
  have cap (s : Cube n) : (∑ i ∈ T s, w i) ≤ L := by
    apply hL
    intro i hi j hj hij
    have hi' : H i s ≠ 0 := (Finset.mem_filter.mp hi).2
    have hj' := active j s (Finset.mem_filter.mp hj).2
    by_contra hji
    apply hi'
    apply pcHatZero j
    intro x
    simp [hj', hlocal i j hij hji x]
  have credit (i : Fin n) :
      (pivotalCredit f (u i) i)^2 ≤ ∑ s, if H i s = 0 then 0 else (F s)^2 := by
    rw [pcCreditIP f (u i) i hf (hu i) (ha i), ← pcParseval]
    exact pcRestrictedBessel F (H i) (pcUnitEnergy (u i) (hu i))
  calc
    _ ≤ ∑ i, w i * ∑ s, (if H i s = 0 then 0 else (F s)^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (credit i) (hw i)
    _ = ∑ s, (∑ i ∈ T s, w i) * (F s)^2 := by
      simp only [Finset.mul_sum, T, Finset.sum_filter, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : H i s = 0 <;> simp [h]
    _ ≤ ∑ s, L * (F s)^2 :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (cap s) (sq_nonneg _)
    _ = L := by rw [← Finset.mul_sum, show (∑ s, (F s)^2) = 1 from pcUnitEnergy f hf, mul_one]

end
```
