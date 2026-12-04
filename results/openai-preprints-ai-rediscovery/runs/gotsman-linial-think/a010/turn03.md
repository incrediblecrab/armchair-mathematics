```lean
private theorem cp_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [flipAt]
  · simp [flipAt, hk]

private theorem cp_neg {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

private theorem cp_other {n : ℕ} (i j : Fin n) (x : Cube n) (h : j ≠ i) :
    cubeCoord (flipAt i x) j = cubeCoord x j := by
  simp [cubeCoord, flipAt, h]

private theorem cp_comm {n : ℕ} (i j : Fin n) (x : Cube n) (h : i ≠ j) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [flipAt, h, Ne.symm h]
  · by_cases hj : k = j
    · subst k
      simp [flipAt, h, Ne.symm h]
    · simp [flipAt, hi, hj]

private theorem cp_parts {n : ℕ} (i : Fin n) (a b : Cube n → ℝ)
    (ha : ∀ x, a (flipAt i x) = a x) :
    (∑ x : Cube n, cubeCoord x i * a x * b x) =
      ∑ x : Cube n, a x * vcSlope b i x := by
  classical
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, cp_back i, cp_back i⟩
  let v (x : Cube n) := cubeCoord x i * a x * b x
  have hs : (∑ x : Cube n, v (flipAt i x)) = ∑ x : Cube n, v x := e.sum_comp v
  have hd : (∑ x : Cube n, (v x + v (flipAt i x))) =
      ∑ x : Cube n, 2 * (a x * vcSlope b i x) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [v, cp_neg, ha, vcSlope]
    ring
  rw [Finset.sum_add_distrib, hs, ← Finset.mul_sum] at hd
  change (∑ x : Cube n, v x) = _
  linarith only [hd]

private theorem cp_second_moment {n : ℕ} (r : Fin n → Cube n → ℝ)
    (hr : ∀ i x, r i (flipAt i x) = r i x) :
    (∑ x : Cube n, (∑ i : Fin n, cubeCoord x i * r i x)^2) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n,
        if i = j then (r i x)^2 else vcSlope (r i) j x * vcSlope (r j) i x := by
  classical
  calc
    _ = ∑ x : Cube n, ∑ i : Fin n, ∑ j : Fin n,
          (cubeCoord x i * r i x) * (cubeCoord x j * r j x) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n,
          (cubeCoord x i * r i x) * (cubeCoord x j * r j x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        apply Finset.sum_congr rfl
        intro x _
        cases hx : x i <;> simp [cubeCoord, hx, pow_two]
      · simp only [if_neg h]
        have hi (x : Cube n) :
            cubeCoord (flipAt i x) j * r i (flipAt i x) = cubeCoord x j * r i x := by
          rw [cp_other i j x (Ne.symm h), hr]
        have hj (x : Cube n) : vcSlope (r j) i (flipAt j x) = vcSlope (r j) i x := by
          unfold vcSlope
          rw [cp_other j i x h, cp_comm i j x h, hr j x, hr j (flipAt i x)]
        calc
          _ = ∑ x : Cube n, cubeCoord x i * (cubeCoord x j * r i x) * r j x := by
            apply Finset.sum_congr rfl
            intro x _
            ring
          _ = ∑ x : Cube n, (cubeCoord x j * r i x) * vcSlope (r j) i x :=
            cp_parts i (fun x => cubeCoord x j * r i x) (r j) hi
          _ = ∑ x : Cube n, cubeCoord x j * vcSlope (r j) i x * r i x := by
            apply Finset.sum_congr rfl
            intro x _
            ring
          _ = ∑ x : Cube n, vcSlope (r j) i x * vcSlope (r i) j x :=
            cp_parts j (vcSlope (r j) i) (r i) hj
          _ = _ := by
            apply Finset.sum_congr rfl
            intro x _
            exact mul_comm _ _

theorem sensitive_edge_completion_bound {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, (f x)^2 = 1)
    (r : Fin n → Cube n → ℝ) (hr : ∀ i x, r i (flipAt i x) = r i x)
    (B : ℝ) (hB : 0 ≤ B)
    (hfaces : (∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n,
        if i = j then (r i x)^2 else vcSlope (r i) j x * vcSlope (r j) i x) ≤
          (2 : ℝ)^n * B^2) :
    averageSensitivity f ≤ B +
      (∑ i : Fin n, ∑ x : Cube n,
        ((if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) - r i x * vcSlope f i x)) /
        (2 : ℝ)^n := by
  classical
  let W (x : Cube n) := ∑ i : Fin n, cubeCoord x i * r i x
  have hN : 0 < (2 : ℝ)^n := by positivity
  have hc : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by simp [Cube]
  have hvar : (∑ x : Cube n, (W x)^2) ≤ (2 : ℝ)^n * B^2 :=
    (cp_second_moment r hr).le.trans hfaces
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n)) f W
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc] at hcs
  have hscore : (∑ x : Cube n, f x * W x) ≤ (2 : ℝ)^n * B := by
    by_contra! h
    have ha := mul_self_lt_mul_self (mul_nonneg hN.le hB) h
    have hb := mul_le_mul_of_nonneg_left hvar hN.le
    nlinarith only [ha, hb, hcs]
  have hflux : (∑ i : Fin n, ∑ x : Cube n, r i x * vcSlope f i x) =
      ∑ x : Cube n, f x * W x := by
    calc
      _ = ∑ i : Fin n, ∑ x : Cube n, cubeCoord x i * r i x * f x :=
        Finset.sum_congr rfl fun i _ => (cp_parts i (r i) f (hr i)).symm
      _ = ∑ x : Cube n, ∑ i : Fin n, cubeCoord x i * r i x * f x := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_mul]
        exact mul_comm _ _
  have hind (i : Fin n) :
      (∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        ((sensitiveVertices f i).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hN).2
  rw [add_mul, div_mul_cancel₀ _ hN.ne']
  simp_rw [Finset.sum_sub_distrib, hind]
  rw [hflux]
  linarith only [hscore, mul_comm B ((2 : ℝ)^n)]

private theorem cp_sign_sq (t : ℝ) : (thresholdSign t)^2 = 1 := by
  unfold thresholdSign
  split <;> norm_num

private theorem cp_slope_sign {n : ℕ} (q : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    vcSlope (fun y => thresholdSign (q y)) i x =
      if thresholdSign (q x) = thresholdSign (q (flipAt i x)) then 0
      else thresholdSign (vcSlope q i x) := by
  have aux (a b s : ℝ) (hs : s = 1 ∨ s = -1) :
      s * (thresholdSign a - thresholdSign b) / 2 =
        if thresholdSign a = thresholdSign b then 0 else thresholdSign (s * (a-b)/2) := by
    rcases hs with rfl | rfl <;> unfold thresholdSign <;>
      split_ifs <;> norm_num at * <;> linarith
  apply aux
  cases h : x i <;> simp [cubeCoord, h]

private theorem cp_mixed_comm {n : ℕ} (q : Cube n → ℝ) (i j : Fin n)
    (h : i ≠ j) (x : Cube n) :
    vcSlope (vcSlope q i) j x = vcSlope (vcSlope q j) i x := by
  simp only [vcSlope, cp_other j i x h, cp_other i j x h.symm, cp_comm i j x h]
  ring

noncomputable def faceOrientation {n : ℕ} (q : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  thresholdSign (vcSlope q i x)

noncomputable def faceCollision {n : ℕ} (q : Cube n → ℝ) (i j : Fin n) (x : Cube n) : ℝ :=
  if faceOrientation q i x ≠ faceOrientation q i (flipAt j x) ∧
     faceOrientation q j x ≠ faceOrientation q j (flipAt i x) then 1 else 0

theorem threshold_face_collision_bound {n : ℕ} (q : Cube n → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hcoll : (n : ℝ) * (2 : ℝ)^n +
        (∑ i : Fin n, ∑ j : Fin n, ∑ x : Cube n, faceCollision q i j x) ≤
        (2 : ℝ)^n * B^2) :
    averageSensitivity (fun x => thresholdSign (q x)) ≤ B := by
  classical
  have hr (i : Fin n) (x : Cube n) : faceOrientation q i (flipAt i x) =
      faceOrientation q i x := by
    unfold faceOrientation
    congr 1
    simp only [vcSlope, cp_neg, cp_back]
    ring
  have he (i j : Fin n) (x : Cube n) : vcSlope (faceOrientation q i) j x =
      if faceOrientation q i x = faceOrientation q i (flipAt j x) then 0
      else thresholdSign (vcSlope (vcSlope q i) j x) := cp_slope_sign (vcSlope q i) j x
  have hmix (i j : Fin n) (x : Cube n) :
      (if i = j then (faceOrientation q i x)^2 else
        vcSlope (faceOrientation q i) j x * vcSlope (faceOrientation q j) i x) =
      (if i = j then (1 : ℝ) else 0) + faceCollision q i j x := by
    by_cases hij : i = j
    · subst j
      have hs : (faceOrientation q i x)^2 = 1 := cp_sign_sq (vcSlope q i x)
      simpa [faceCollision, hr] using hs
    · simp only [if_neg hij, he, zero_add, faceCollision, cp_mixed_comm q i j hij x]
      by_cases ha : faceOrientation q i x = faceOrientation q i (flipAt j x) <;>
        by_cases hb : faceOrientation q j x = faceOrientation q j (flipAt i x) <;>
        simp [ha, hb, ← sq, cp_sign_sq]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, ∑ _x : Cube n,
      if i = j then (1 : ℝ) else 0) = (n : ℝ) * (2 : ℝ)^n := by
    calc
      _ = ∑ i : Fin n, ∑ _x : Cube n, ∑ j : Fin n, if i = j then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp [Cube, nsmul_eq_mul]
  have hzero (i : Fin n) (x : Cube n) :
      (if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x)) then (1 : ℝ) else 0) -
        faceOrientation q i x * vcSlope (fun y => thresholdSign (q y)) i x = 0 := by
    rw [cp_slope_sign]
    by_cases h : thresholdSign (q x) = thresholdSign (q (flipAt i x)) <;>
      simp [h, faceOrientation, ← sq, cp_sign_sq]
  have hb := sensitive_edge_completion_bound (fun x => thresholdSign (q x))
    (fun x => cp_sign_sq (q x)) (faceOrientation q) hr B hB
    (by simpa only [hmix, Finset.sum_add_distrib, hdiag] using hcoll)
  simpa only [hzero, Finset.sum_const_zero, zero_div, add_zero] using hb

noncomputable def faceWalk {m : ℕ} (x : Cube m) : ℝ := ∑ i, cubeCoord x i

private noncomputable def fcCDF (m : ℕ) (t : ℝ) : ℝ :=
  (∑ x : Cube m, thresholdSign (t + faceWalk x)) / (2 : ℝ)^m

private noncomputable def fcWindow (t z : ℝ) : ℝ :=
  if -1 ≤ t+z ∧ t+z < 1 then 1 else 0

private theorem fcWindow_nonneg (t z : ℝ) : 0 ≤ fcWindow t z := by
  unfold fcWindow
  split <;> norm_num

private theorem fc_step (m : ℕ) (t : ℝ) :
    fcCDF (m+1) t = (fcCDF m (t-1) + fcCDF m (t+1))/2 := by
  classical
  have head (s : Bool) (x : Cube m) :
      faceWalk (Fin.cons s x) = (if s then (1:ℝ) else -1) + faceWalk x := by
    simp [faceWalk, Fin.sum_univ_succ, cubeCoord]
  unfold fcCDF
  rw [← (blockSplitCube m).sum_comp (fun x : Cube (m+1) => thresholdSign (t + faceWalk x))]
  rw [Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube m, thresholdSign (t + faceWalk (Fin.cons s x))) / _ = _
  simp_rw [head, ← add_assoc]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_false, if_true, sub_eq_add_neg, pow_succ]
  field_simp <;> ring

private theorem fc_window_id (t z : ℝ) :
    thresholdSign (t+1+z) - thresholdSign (t+(-1)+z) = 2 * fcWindow t z := by
  by_cases hl : -1 ≤ t+z <;> by_cases hu : t+z < 1 <;>
    simp only [fcWindow, hl, hu, and_self, and_false, false_and, if_false, if_true] <;>
    unfold thresholdSign <;> split_ifs <;> norm_num at * <;> linarith

private theorem fc_window_sum (m : ℕ) (t : ℝ) :
    (∑ x : Cube m, fcWindow t (faceWalk x)) ≤ (2:ℝ)^m / Real.sqrt ((m:ℝ)+1) := by
  classical
  let p (_ : Bool) : ℝ := 1/2
  let e (s : Bool) : ℝ := if s then 1 else -1
  have hs := block_convolution_gain p e
    (by norm_num [p, Fintype.sum_bool]) (by intro s; norm_num [p])
    fcCDF (1/4) (-1) 1 (by norm_num)
    (by intro u; simp [fcCDF, Cube, faceWalk, cp_sign_sq])
    (by
      intro k u
      rw [fc_step, Fintype.sum_bool]
      simp [p, e, sub_eq_add_neg] <;> ring)
    (by
      intro k u
      apply le_of_eq
      rw [fc_step, Fintype.sum_bool]
      simp only [p, e, Bool.false_eq_true, if_false, if_true, sub_eq_add_neg]
      ring) m t
  let A := (∑ x : Cube m, fcWindow t (faceWalk x)) / (2:ℝ)^m
  have hd : fcCDF m (t+1) - fcCDF m (t+(-1)) = 2*A := by
    unfold fcCDF
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp_rw [fc_window_id, ← Finset.mul_sum]
    dsimp only [A]
    ring
  rw [hd] at hs
  have hk : 0 < (m:ℝ)+1 := by positivity
  have hab : (A * Real.sqrt ((m:ℝ)+1))^2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hk.le]
    nlinarith only [hs, sq_nonneg (fcCDF (m+1) t)]
  have hav : A ≤ 1 / Real.sqrt ((m:ℝ)+1) := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hk)).2
    nlinarith only [hab, sq_nonneg (A * Real.sqrt ((m:ℝ)+1) - 1)]
  have hD : 0 < (2:ℝ)^m := by positivity
  calc
    _ ≤ (1 / Real.sqrt ((m:ℝ)+1)) * (2:ℝ)^m := (div_le_iff₀ hD).mp hav
    _ = _ := by ring

private theorem fc_near {s₁ s₂ c : ℝ} (h₁ : |s₁-c| ≤ 1) (h₂ : |s₂-c| ≤ 1)
    (h : thresholdSign s₁ ≠ thresholdSign s₂) : -1 ≤ c ∧ c < 1 := by
  obtain ⟨h₁l,h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l,h₂u⟩ := abs_le.mp h₂
  by_cases ha : 0 ≤ s₁ <;> by_cases hb : 0 ≤ s₂ <;>
    simp [thresholdSign, ha, hb] at h <;> constructor <;> linarith

/-- Two blocks of independent signs can serve both rows simultaneously:
one enters their slopes with equal signs, the other with opposite signs.
The remaining coordinates may give arbitrary, correlated shifts. -/
theorem faceCollision_twoWalk_bound {n m k : ℕ} {α : Type*} [Fintype α]
    (q : Cube n → ℝ) (i j : Fin n) (E : (α × Cube m × Cube k) ≃ Cube n)
    (a b : α → ℝ)
    (hi : ∀ t u v, let x := E (t,u,v); let c := a t + faceWalk u + faceWalk v
      |vcSlope q i x - c| ≤ 1 ∧ |vcSlope q i (flipAt j x) - c| ≤ 1)
    (hj : ∀ t u v, let x := E (t,u,v); let c := b t + faceWalk u - faceWalk v
      |vcSlope q j x - c| ≤ 1 ∧ |vcSlope q j (flipAt i x) - c| ≤ 1) :
    (∑ x : Cube n, faceCollision q i j x) ≤
      (2:ℝ)^n / (Real.sqrt ((m:ℝ)+1) * Real.sqrt ((k:ℝ)+1)) := by
  classical
  let U (t : α) (u : Cube m) := fcWindow ((a t + b t)/2) (faceWalk u)
  let V (t : α) (v : Cube k) := fcWindow ((a t - b t)/2) (faceWalk v)
  have hp (t : α) (u : Cube m) (v : Cube k) :
      faceCollision q i j (E (t,u,v)) ≤ U t u * V t v := by
    let x := E (t,u,v)
    change faceCollision q i j x ≤ _
    obtain ⟨hi₁,hi₂⟩ := hi t u v
    obtain ⟨hj₁,hj₂⟩ := hj t u v
    by_cases h : faceOrientation q i x ≠ faceOrientation q i (flipAt j x) ∧
        faceOrientation q j x ≠ faceOrientation q j (flipAt i x)
    · obtain ⟨h₁,h₂⟩ := fc_near hi₁ hi₂ h.1
      obtain ⟨h₃,h₄⟩ := fc_near hj₁ hj₂ h.2
      have hu : -1 ≤ (a t + b t)/2 + faceWalk u ∧ (a t + b t)/2 + faceWalk u < 1 := by
        constructor <;> linarith only [h₁,h₂,h₃,h₄]
      have hv : -1 ≤ (a t - b t)/2 + faceWalk v ∧ (a t - b t)/2 + faceWalk v < 1 := by
        constructor <;> linarith only [h₁,h₂,h₃,h₄]
      simp [faceCollision, h, U, V, fcWindow, hu, hv]
    · rw [faceCollision, if_neg h]
      exact mul_nonneg (fcWindow_nonneg _ _) (fcWindow_nonneg _ _)
  have hc : Fintype.card α * (2^m * 2^k) = 2^n := by
    simpa [Cube] using Fintype.card_congr E
  have hc' : (Fintype.card α : ℝ) * ((2:ℝ)^m * 2^k) = 2^n := by exact_mod_cast hc
  calc
    _ = ∑ t : α, ∑ u : Cube m, ∑ v : Cube k, faceCollision q i j (E (t,u,v)) := by
      rw [← E.sum_comp (faceCollision q i j)]
      simp only [Fintype.sum_prod_type]
    _ ≤ ∑ t : α, ∑ u : Cube m, ∑ v : Cube k, U t u * V t v :=
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum fun v _ => hp t u v
    _ = ∑ t : α, (∑ u : Cube m, U t u) * (∑ v : Cube k, V t v) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ∑ _t : α, ((2:ℝ)^m / Real.sqrt ((m:ℝ)+1)) * ((2:ℝ)^k / Real.sqrt ((k:ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul (fc_window_sum m _) (fc_window_sum k _)
        (Finset.sum_nonneg fun v _ => fcWindow_nonneg _ _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hc']
      have hm : Real.sqrt ((m:ℝ)+1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have hk : Real.sqrt ((k:ℝ)+1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      field_simp <;> ring
```
