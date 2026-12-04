```lean
set_option maxHeartbeats 3000000 in
theorem local_sum_sensitivity_sq
    {κ : Type*} {n : ℕ} (K : Finset κ) (S : κ → Finset (Fin n))
    (q : κ → Cube n → ℝ)
    (hq : ∀ k ∈ K, ∀ i ∉ S k, ∀ x, q k (flipAt i x) = q k x) :
    (averageSensitivity (fun x : Cube n => thresholdSign (∑ k ∈ K, q k x)))^2 ≤
      (n : ℝ) + ∑ k ∈ K, ((S k).card : ℝ) * (((S k).card - 1 : ℕ) : ℝ) := by
  classical
  let u (x : Cube n) : ℝ := ∑ k ∈ K, q k x
  let f (x : Cube n) := thresholdSign (u x)
  let sg (a : ℝ) : ℝ := if 0 < a then 1 else if a < 0 then -1 else 0
  let g (i : Fin n) (x : Cube n) := sg (u x - u (flipAt i x))
  let D := (2 : ℝ)^n
  have hD : 0 < D := by dsimp [D]; positivity
  have mass (r : ℝ) : (∑ _x : Cube n, r) = D * r := by
    simp [D, Cube, Fintype.card_pi]
  have invol (i : Fin n) (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext l
    by_cases h : l = i
    · subst l; simp [flipAt]
    · simp [flipAt, h]
  have comm (i j : Fin n) (x : Cube n) :
      flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
    by_cases h : i = j
    · subst j; rfl
    funext l
    by_cases hi : l = i
    · subst l; simp [flipAt, h]
    by_cases hj : l = j
    · subst l; simp [flipAt, Ne.symm h]
    · simp [flipAt, hi, hj]
  let E (i : Fin n) : Cube n ≃ Cube n :=
    ⟨flipAt i, flipAt i, invol i, invol i⟩
  have sg_neg (a : ℝ) : sg (-a) = -sg a := by
    rcases lt_trichotomy a 0 with h | h | h
    · have hn : 0 < -a := by linarith
      simp [sg, h, not_lt.mpr h.le, hn]
    · subst a; norm_num [sg]
    · have hn : -a < 0 := by linarith
      simp [sg, h, hn, not_lt.mpr hn.le]
  have anti (i : Fin n) (x : Cube n) : g i (flipAt i x) = -g i x := by
    dsimp only [g]
    rw [invol, ← sg_neg]
    congr 1
    ring
  have stable (i j : Fin n) (h : ¬∃ k ∈ K, i ∈ S k ∧ j ∈ S k) (x : Cube n) :
      g i (flipAt j x) = g i x := by
    apply congrArg sg
    dsimp only [u]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hi : i ∈ S k
    · have hj : j ∉ S k := fun hj => h ⟨k, hk, hi, hj⟩
      rw [comm i j x, hq k hk j hj x, hq k hk j hj (flipAt i x)]
    · rw [hq k hk i hi (flipAt j x), hq k hk i hi x, sub_self, sub_self]
  have edge (i : Fin n) (x : Cube n) :
      2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        (f x - f (flipAt i x)) * g i x := by
    by_cases ha : 0 ≤ u x <;> by_cases hb : 0 ≤ u (flipAt i x)
    · simp [f, thresholdSign, ha, hb]
    · have hg : 0 < u x - u (flipAt i x) := by linarith
      have hv : g i x = 1 := by simp only [g, sg, if_pos hg]
      rw [hv]
      norm_num [f, thresholdSign, ha, hb]
    · have hg : u x - u (flipAt i x) < 0 := by linarith
      have hv : g i x = -1 := by
        simp only [g, sg, if_neg (not_lt.mpr hg.le), if_pos hg]
      rw [hv]
      norm_num [f, thresholdSign, ha, hb]
    · simp [f, thresholdSign, ha, hb]
  have count (i : Fin n) :
      ((sensitiveVertices f i).card : ℝ) = ∑ x, f x * g i x := by
    have he :
        (∑ x : Cube n, 2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0)) =
          ∑ x : Cube n, (f x - f (flipAt i x)) * g i x :=
      Finset.sum_congr rfl fun x _ => edge i x
    have hp := (E i).sum_comp (fun x => f x * g i x)
    change (∑ x, f (flipAt i x) * g i (flipAt i x)) = ∑ x, f x * g i x at hp
    simp only [anti, mul_neg, Finset.sum_neg_distrib] at hp
    simp only [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib] at he
    have hc : ((sensitiveVertices f i).card : ℝ) =
        ∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0 := by
      simp only [sensitiveVertices, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    linarith only [hc, hp, he]
  let V (k : κ) (i j : Fin n) : ℝ :=
    if i ∈ S k ∧ j ∈ (S k).erase i then 1 else 0
  let W (i j : Fin n) : ℝ := (if i = j then 1 else 0) + ∑ k ∈ K, V k i j
  have hv (k : κ) (i j : Fin n) : 0 ≤ V k i j := by
    dsimp only [V]; split_ifs <;> norm_num
  have corr (i j : Fin n) : (∑ x, g i x * g j x) ≤ W i j * D := by
    have hs : (∑ x, g i x * g j x) ≤ D := by
      calc
        _ ≤ ∑ _x : Cube n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          dsimp only [g, sg]
          split_ifs <;> norm_num
        _ = D := by rw [mass, mul_one]
    have large (hw : 1 ≤ W i j) : (∑ x, g i x * g j x) ≤ W i j * D :=
      hs.trans (by simpa using mul_le_mul_of_nonneg_right hw hD.le)
    have hsum : 0 ≤ ∑ k ∈ K, V k i j := Finset.sum_nonneg fun k _ => hv k i j
    by_cases hij : i = j
    · apply large
      dsimp only [W]
      rw [if_pos hij]
      linarith
    by_cases h : ∃ k ∈ K, i ∈ S k ∧ j ∈ S k
    · obtain ⟨k, hk, hi, hj⟩ := h
      have hk1 : V k i j = 1 := by simp [V, hi, hj, Ne.symm hij]
      have hle := Finset.single_le_sum (f := fun k => V k i j)
        (fun k _ => hv k i j) hk
      rw [hk1] at hle
      apply large
      simpa [W, hij] using hle
    · have hh := (E j).sum_comp (fun x => g i x * g j x)
      change (∑ x, g i (flipAt j x) * g j (flipAt j x)) = ∑ x, g i x * g j x at hh
      simp only [stable i j h, anti, mul_neg, Finset.sum_neg_distrib] at hh
      have hz : (∑ x, g i x * g j x) = 0 := by linarith only [hh]
      rw [hz]
      apply mul_nonneg _ hD.le
      simpa [W, hij] using hsum
  have setMass (s : Finset (Fin n)) (v : ℝ) :
      (∑ i : Fin n, if i ∈ s then v else 0) = (s.card : ℝ) * v := by
    rw [← Finset.sum_filter]
    have hh : Finset.univ.filter (fun i : Fin n => i ∈ s) = s := by ext; simp
    rw [hh]
    simp
  have maskMass (k : κ) : (∑ i, ∑ j, V k i j) =
      ((S k).card : ℝ) * (((S k).card - 1 : ℕ) : ℝ) := by
    rw [← setMass]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S k
    · simp only [V, hi, true_and, if_true]
      rw [setMass, Finset.card_erase_of_mem hi, mul_one]
    · simp [V, hi]
  have totalW : (∑ i, ∑ j, W i j) =
      (n : ℝ) + ∑ k ∈ K, ((S k).card : ℝ) * (((S k).card - 1 : ℕ) : ℝ) := by
    have hs : (∑ i, ∑ j, ∑ k ∈ K, V k i j) = ∑ k ∈ K, ∑ i, ∑ j, V k i j := by
      calc
        _ = ∑ i, ∑ k ∈ K, ∑ j, V k i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    simp only [W, Finset.sum_add_distrib, hs, maskMass]
    simp
  let G (x : Cube n) := ∑ i, g i x
  let I := averageSensitivity f
  have firstMoment : (∑ x, f x * G x) = I * D := by
    calc
      _ = ∑ i, ∑ x, f x * g i x := by
        simp only [G, Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ i, ((sensitiveVertices f i).card : ℝ) :=
        Finset.sum_congr rfl fun i _ => (count i).symm
      _ = _ := by
        dsimp only [I, averageSensitivity]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        exact (div_mul_cancel₀ _ hD.ne').symm
  have square (x : Cube n) : (G x)^2 = ∑ i, ∑ j, g i x * g j x := by
    dsimp only [G]
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have secondMoment : (∑ x, (G x)^2) ≤ (∑ i, ∑ j, W i j) * D := by
    calc
      _ = ∑ i, ∑ j, ∑ x, g i x * g j x := by
        simp_rw [square]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ ≤ ∑ i, ∑ j, W i j * D :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => corr i j
      _ = _ := by simp only [Finset.sum_mul]
  have f2 (x : Cube n) : (f x)^2 = 1 := by
    dsimp only [f, thresholdSign]; split_ifs <;> norm_num
  have center (x : Cube n) :
      (G x - I*f x)^2 = (G x)^2 - (2*I)*(f x*G x) + I^2 := by
    have hh : I^2 * (f x)^2 = I^2 := by rw [f2, mul_one]
    nlinarith only [hh]
  have var : 0 ≤ ∑ x : Cube n, (G x - I*f x)^2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  simp only [center, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, firstMoment, mass] at var
  rw [totalW] at secondMoment
  change I^2 ≤ _
  apply (mul_le_mul_iff_of_pos_right hD).mp
  nlinarith only [var, secondMoment]

theorem polynomialThreshold_sparse_interaction_bound
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (averageSensitivity (polynomialThreshold p))^2 ≤
      (n : ℝ) + ∑ m ∈ p.support, (m.support.card : ℝ) *
        ((m.support.card - 1 : ℕ) : ℝ) := by
  classical
  let q (m : Fin n →₀ ℕ) (x : Cube n) : ℝ :=
    p.coeff m * ∏ i ∈ m.support, cubeCoord x i ^ m i
  have hq (m : Fin n →₀ ℕ) (_hm : m ∈ p.support) (i : Fin n)
      (hi : i ∉ m.support) (x : Cube n) : q m (flipAt i x) = q m x := by
    dsimp only [q]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [cubeCoord, flipAt, hji]
  have repr (x : Cube n) : polynomialValue p x = ∑ m ∈ p.support, q m x := by
    first
    | rfl
    | simp [polynomialValue, MvPolynomial.eval, MvPolynomial.eval₂_eq, q, Finsupp.sum]
  have hf : polynomialThreshold p =
      fun x : Cube n => thresholdSign (∑ m ∈ p.support, q m x) := by
    funext x
    exact congrArg thresholdSign (repr x)
  rw [hf]
  exact local_sum_sensitivity_sq p.support (fun m => m.support) q hq
```
