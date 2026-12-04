```lean
noncomputable def fluxPrefixMax {n : ℕ} (w : Fin n → ℝ) :
    List (Fin n) → Cube n → ℝ
  | [], _ => 0
  | i :: l, x => max 0 (w i * cubeCoord x i + fluxPrefixMax w l x)

private theorem chainFlip_inv {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem chainFlip_sum {n : ℕ} (i : Fin n) (F : Cube n → ℝ) :
    (∑ x, F (flipAt i x)) = ∑ x, F x := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, chainFlip_inv i, chainFlip_inv i⟩
  exact e.sum_comp F

theorem flux_flip_odd_sum {n : ℕ} (i : Fin n) (F : Cube n → ℝ)
    (h : ∀ x, F (flipAt i x) = -F x) : ∑ x, F x = 0 := by
  have H := chainFlip_sum i F
  simp_rw [h] at H
  rw [Finset.sum_neg_distrib] at H
  linarith

theorem fluxPrefixMax_energy {n : ℕ} (w : Fin n → ℝ) (l : List (Fin n))
    (hl : l.Nodup) :
    (∑ x : Cube n, (fluxPrefixMax w l x)^2) ≤
      ((Finset.univ : Finset (Cube n)).card : ℝ) *
        (l.map (fun i => (w i)^2)).sum := by
  classical
  have freeze (s : List (Fin n)) (i : Fin n) (hi : i ∉ s) (x : Cube n) :
      fluxPrefixMax w s (flipAt i x) = fluxPrefixMax w s x := by
    induction s with
    | nil => rfl
    | cons j s ih =>
      have hji : j ≠ i := by
        rintro rfl
        exact hi (by simp)
      have his : i ∉ s := fun h => hi (by simp [h])
      have hc : cubeCoord (flipAt i x) j = cubeCoord x j := by
        simp [cubeCoord, flipAt, hji]
      simp only [fluxPrefixMax, hc, ih his]
  induction l with
  | nil => simp [fluxPrefixMax]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have cross :
        (∑ x : Cube n, (w i * cubeCoord x i) * fluxPrefixMax w l x) = 0 := by
      apply flux_flip_odd_sum i
      intro x
      have hc : cubeCoord (flipAt i x) i = -cubeCoord x i := by
        cases hx : x i <;> simp [cubeCoord, flipAt, hx]
      rw [hc, freeze l i hi x]
      ring
    calc
      _ ≤ ∑ x : Cube n, ((w i)^2 + (fluxPrefixMax w l x)^2 +
            2 * ((w i * cubeCoord x i) * fluxPrefixMax w l x)) := by
        apply Finset.sum_le_sum
        intro x _
        have hc : (w i * cubeCoord x i)^2 = (w i)^2 := by
          cases hx : x i <;> simp [cubeCoord, hx]
        rw [fluxPrefixMax]
        calc
          _ ≤ (w i * cubeCoord x i + fluxPrefixMax w l x)^2 := by
            rcases le_total 0 (w i * cubeCoord x i + fluxPrefixMax w l x) with h | h
            · rw [max_eq_right h]
            · rw [max_eq_left h]
              simpa using sq_nonneg (w i * cubeCoord x i + fluxPrefixMax w l x)
          _ = _ := by linarith only [hc]
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, cross, mul_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul, List.map_cons, List.sum_cons, mul_add]
        linarith only [ih ht]

private theorem chainSupport_dir {n : ℕ} (u : Cube n → ℝ) (i : Fin n)
    (g : Cube n → ℝ)
    (hg : ∀ x, 0 ≤ u x → u x - u (flipAt i x) ≤ 2 * cubeCoord x i * g x) :
    ((sensitiveVertices (fun x => thresholdSign (u x)) i).card : ℝ) ≤
      2 * ∑ x : Cube n, if 0 ≤ u x then cubeCoord x i * thresholdSign (g x) else 0 := by
  classical
  let b (x : Cube n) : ℝ :=
    if thresholdSign (u x) ≠ thresholdSign (u (flipAt i x)) then 1 else 0
  let F (x : Cube n) : ℝ :=
    if 0 ≤ u x then cubeCoord x i * thresholdSign (g x) else 0
  have edge (x : Cube n) : b x ≤ F x + F (flipAt i x) := by
    have h₁ := hg x
    have h₂ := hg (flipAt i x)
    have cy : cubeCoord (flipAt i x) i = -cubeCoord x i := by
      cases hx : x i <;> simp [cubeCoord, flipAt, hx]
    have cx : cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
      cases hx : x i <;> simp [cubeCoord, hx]
    rw [chainFlip_inv, cy] at h₂
    dsimp only [b, F]
    rw [cy]
    rcases cx with h | h <;> rw [h] at h₁ h₂ ⊢ <;>
      by_cases ha : 0 ≤ u x <;> by_cases hb : 0 ≤ u (flipAt i x) <;>
      by_cases hv : 0 ≤ g x <;> by_cases hw : 0 ≤ g (flipAt i x) <;>
      simp [ha, hb] at h₁ h₂ <;>
      norm_num [thresholdSign, ha, hb, hv, hw] <;> linarith
  calc
    _ = ∑ x, b x := by
      dsimp only [b]
      rw [← Finset.sum_filter]
      simp [sensitiveVertices]
    _ ≤ ∑ x, (F x + F (flipAt i x)) := Finset.sum_le_sum fun x _ => edge x
    _ = _ := by rw [Finset.sum_add_distrib, chainFlip_sum, two_mul]

/-- At each nonnegative vertex, suppose supporting slopes can be chosen whose
signs agree with a fixed orientation on a prefix and oppose it on the suffix.
The coordinate order is fixed, but the cut may depend on the entire vertex. -/
theorem threshold_ordered_support_bound {n : ℕ} (hn : 0 < n)
    (u : Cube n → ℝ) (g : Fin n → Cube n → ℝ)
    (hg : ∀ i x, 0 ≤ u x → u x - u (flipAt i x) ≤ 2 * cubeCoord x i * g i x)
    (l : List (Fin n)) (hl : l.Nodup) (hall : l.toFinset = Finset.univ)
    (w : Fin n → ℝ) (hw : ∀ i, (w i)^2 = 1)
    (hcut : ∀ x, 0 ≤ u x → ∃ k : ℕ,
      (∀ i ∈ l.take k, thresholdSign (g i x) = w i) ∧
      (∀ i ∈ l.drop k, thresholdSign (g i x) = -w i)) :
    averageSensitivity (fun x => thresholdSign (u x)) ≤ 4 * Real.sqrt (n : ℝ) := by
  classical
  let v (x : Cube n) (i : Fin n) := w i * cubeCoord x i
  let lin (s : List (Fin n)) (x : Cube n) := (s.map (v x)).sum
  let M := fluxPrefixMax w l
  let F (i : Fin n) (x : Cube n) : ℝ :=
    if 0 ≤ u x then cubeCoord x i * thresholdSign (g i x) else 0
  have collect (s : List (Fin n)) (hs : s.Nodup) (t : Fin n → ℝ) :
      (s.map t).sum = ∑ i ∈ s.toFinset, t i := by
    induction s with
    | nil => simp
    | cons i s ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hs
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hi), ih ht]
  have allList (t : Fin n → ℝ) : (l.map t).sum = ∑ i, t i := by
    rw [collect l hl, hall]
  have pre (s : List (Fin n)) (k : ℕ) (x : Cube n) :
      lin (s.take k) x ≤ fluxPrefixMax w s x := by
    induction s generalizing k with
    | nil => simp [lin, fluxPrefixMax]
    | cons i s ih =>
      cases k with
      | zero => simp [lin, fluxPrefixMax]
      | succ k =>
        simpa [lin, v, fluxPrefixMax] using
          (add_le_add (le_refl (w i * cubeCoord x i)) (ih k)).trans (le_max_right 0 _)
  have sumEq (s : List (Fin n)) (a b : Fin n → ℝ) (h : ∀ i ∈ s, a i = b i) :
      (s.map a).sum = (s.map b).sum := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]
  have negsum (s : List (Fin n)) (x : Cube n) :
      (s.map (fun i => -v x i)).sum = -lin s x := by
    induction s with
    | nil => simp [lin]
    | cons i s ih =>
      simp only [lin, List.map_cons, List.sum_cons] at ih ⊢
      linarith only [ih]
  have env (x : Cube n) : (∑ i, F i x) ≤ 2 * M x - lin l x := by
    by_cases hu : 0 ≤ u x
    · obtain ⟨k, ha, hb⟩ := hcut x hu
      have splitSum (t : Fin n → ℝ) : (l.map t).sum =
          ((l.take k).map t).sum + ((l.drop k).map t).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      have A : ((l.take k).map (fun i => F i x)).sum = lin (l.take k) x :=
        sumEq _ _ _ (fun i hi => by simp [F, hu, ha i hi, v, mul_comm])
      have B : ((l.drop k).map (fun i => F i x)).sum = -lin (l.drop k) x :=
        (sumEq _ _ (fun i => -v x i)
          (fun i hi => by simp [F, hu, hb i hi, v, mul_comm])).trans (negsum _ x)
      have ht : lin l x = lin (l.take k) x + lin (l.drop k) x := splitSum (v x)
      rw [← allList (fun i => F i x), splitSum, A, B]
      dsimp only [M]
      linarith only [ht, pre l k x]
    · have hfull : lin l x ≤ M x := by simpa [M] using pre l l.length x
      have hpos : 0 ≤ M x := by simpa [lin, M] using pre l 0 x
      simp only [F, if_neg hu, Finset.sum_const_zero]
      linarith only [hfull, hpos]
  have lin_zero : (∑ x : Cube n, lin l x) = 0 := by
    dsimp only [lin]
    simp_rw [allList]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    apply flux_flip_odd_sum i
    intro x
    cases hx : x i <;> simp [v, cubeCoord, flipAt, hx]
  let N := (2 : ℝ)^n
  have hcard : ((Finset.univ : Finset (Cube n)).card : ℝ) = N := by
    simp [Cube, N, Fintype.card_pi]
  have energy : (∑ x : Cube n, (M x)^2) ≤ N * (n : ℝ) := by
    have h := fluxPrefixMax_energy w l hl
    rw [hcard, allList] at h
    simpa [M, hw] using h
  have meanBound : (∑ x : Cube n, M x) ≤ N * Real.sqrt (n : ℝ) := by
    have H := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
    have he (x : Cube n) : 2 * Real.sqrt (n : ℝ) * M x ≤ (M x)^2 + (n : ℝ) := by
      nlinarith only [sq_nonneg (M x - Real.sqrt (n : ℝ)), H]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at h
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * Real.sqrt (n : ℝ) by positivity)).mp
    calc
      _ ≤ _ := h
      _ ≤ N * (n : ℝ) + N * (n : ℝ) := add_le_add energy le_rfl
      _ = _ := by linear_combination -2 * N * H
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (show 0 < (2 : ℝ)^n by positivity)).mpr
  calc
    _ ≤ ∑ i : Fin n, 2 * ∑ x : Cube n, F i x :=
      Finset.sum_le_sum fun i _ => chainSupport_dir u i (g i) (hg i)
    _ = 2 * ∑ x : Cube n, ∑ i : Fin n, F i x := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ x : Cube n, (2 * M x - lin l x) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => env x) (by norm_num)
    _ = 4 * (∑ x : Cube n, M x) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, lin_zero]
      ring
    _ ≤ 4 * (N * Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left meanBound (by norm_num)
    _ = _ := by dsimp only [N]; ring
```
