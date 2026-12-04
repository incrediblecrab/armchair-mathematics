```lean
private theorem dfBack {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext k
  by_cases h : k = i
  · subst k
    simp [flipAt]
  · simp [flipAt, h]

private theorem dfNeg {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

private theorem dfOther {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Cube n) :
    cubeCoord (flipAt i x) j = cubeCoord x j := by
  simp [cubeCoord, flipAt, h]

private theorem dfComm {n : ℕ} (i j : Fin n) (x : Cube n) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  by_cases he : i = j
  · subst j
    rfl
  funext k
  by_cases hi : k = i
  · subst k
    simp [flipAt, he, Ne.symm he]
  · by_cases hj : k = j
    · subst k
      simp [flipAt, he, Ne.symm he]
    · simp [flipAt, hi, hj]

private theorem dfIBP {n : ℕ} (i : Fin n) (u w : Cube n → ℝ)
    (hw : ∀ x, w (flipAt i x) = w x) :
    (∑ x, cubeCoord x i * w x * u x) = ∑ x, w x * vcSlope u i x := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, dfBack i, dfBack i⟩
  let A (x : Cube n) := cubeCoord x i * w x * u x
  have he : (∑ x, A (flipAt i x)) = ∑ x, A x := e.sum_comp A
  have point (x : Cube n) : w x * vcSlope u i x = (A x + A (flipAt i x)) / 2 := by
    dsimp only [A, vcSlope]
    rw [dfNeg, hw]
    ring
  change (∑ x, A x) = _
  simp_rw [point]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, he] <;> ring

private theorem dfCross {n : ℕ} (g : Fin n → Cube n → ℝ)
    (hg : ∀ i x, g i (flipAt i x) = g i x) {i j : Fin n} (h : i ≠ j) :
    (∑ x, (cubeCoord x i * g i x) * (cubeCoord x j * g j x)) =
      ∑ x, vcSlope (g i) j x * vcSlope (g j) i x := by
  have hi (x : Cube n) :
      cubeCoord (flipAt i x) j * g i (flipAt i x) = cubeCoord x j * g i x := by
    rw [dfOther (Ne.symm h), hg]
  have hj (x : Cube n) : vcSlope (g j) i (flipAt j x) = vcSlope (g j) i x := by
    unfold vcSlope
    rw [dfOther h, hg j, dfComm i j, hg j]
  calc
    _ = ∑ x, cubeCoord x i * (cubeCoord x j * g i x) * g j x := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x, (cubeCoord x j * g i x) * vcSlope (g j) i x :=
      dfIBP i (g j) (fun x => cubeCoord x j * g i x) hi
    _ = ∑ x, cubeCoord x j * vcSlope (g j) i x * g i x := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x, vcSlope (g j) i x * vcSlope (g i) j x :=
      dfIBP j (g i) (vcSlope (g j) i) hj
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      exact mul_comm _ _

theorem cubeDivergenceEnergy {n : ℕ} (g : Fin n → Cube n → ℝ)
    (hg : ∀ i x, g i (flipAt i x) = g i x) :
    (∑ x, (∑ i, cubeCoord x i * g i x)^2) =
      (∑ i, ∑ x, (g i x)^2) +
      ∑ i, ∑ j, ∑ x, vcSlope (g i) j x * vcSlope (g j) i x := by
  classical
  have pair (i j : Fin n) :
      (∑ x, (cubeCoord x i * g i x) * (cubeCoord x j * g j x)) =
        (if j = i then ∑ x, (g i x)^2 else 0) +
        ∑ x, vcSlope (g i) j x * vcSlope (g j) i x := by
    by_cases h : j = i
    · subst j
      have hz (x : Cube n) : vcSlope (g i) i x = 0 := by simp [vcSlope, hg]
      have hs (x : Cube n) :
          (cubeCoord x i * g i x) * (cubeCoord x i * g i x) = (g i x)^2 := by
        cases hx : x i <;> simp [cubeCoord, hx, pow_two]
      simp only [if_true, hz, zero_mul, Finset.sum_const_zero, add_zero, hs]
    · simpa only [if_neg h, zero_add] using dfCross g hg (Ne.symm h)
  calc
    _ = ∑ x, ∑ i, ∑ j, (cubeCoord x i * g i x) * (cubeCoord x j * g j x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ x, (cubeCoord x i * g i x) * (cubeCoord x j * g j x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by simp_rw [pair]; simp [Finset.sum_add_distrib]

private theorem dfEnergyBound {n : ℕ} (g : Fin n → Cube n → ℝ)
    (hg : ∀ i x, g i (flipAt i x) = g i x) :
    (∑ x, (∑ i, cubeCoord x i * g i x)^2) ≤
      (∑ i, ∑ x, (g i x)^2) + ∑ i, ∑ j, ∑ x, (vcSlope (g i) j x)^2 := by
  rw [cubeDivergenceEnergy g hg]
  refine add_le_add le_rfl ?_
  have point (i j : Fin n) (x : Cube n) :
      2 * (vcSlope (g i) j x * vcSlope (g j) i x) ≤
        (vcSlope (g i) j x)^2 + (vcSlope (g j) i x)^2 := by
    nlinarith only [sq_nonneg (vcSlope (g i) j x - vcSlope (g j) i x)]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) fun x _ => point i j x
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hh
  have swap : (∑ i, ∑ j, ∑ x, (vcSlope (g j) i x)^2) =
      ∑ i, ∑ j, ∑ x, (vcSlope (g i) j x)^2 := Finset.sum_comm
  rw [swap] at hh
  linarith only [hh]

theorem cubeDirichletFluxBudget {n : ℕ} (f : Cube n → ℝ) (g : Fin n → Cube n → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hf : ∀ x, (f x)^2 ≤ 1)
    (hg : ∀ i x, g i (flipAt i x) = g i x) (hg₁ : ∀ i x, (g i x)^2 ≤ 1)
    (hE : (∑ i, ∑ j, ∑ x, (vcSlope (g i) j x)^2) ≤ K * (2 : ℝ)^n) :
    (∑ i, ∑ x, g i x * vcSlope f i x) / (2 : ℝ)^n ≤ Real.sqrt ((n : ℝ)+K) := by
  let N := (2 : ℝ)^n
  let H (x : Cube n) := ∑ i, cubeCoord x i * g i x
  have hN : 0 < N := by dsimp [N]; positivity
  have hcount : (∑ _x : Cube n, (1 : ℝ)) = N := by simp [Cube, N]
  have bound (z : Cube n → ℝ) (hz : ∀ x, (z x)^2 ≤ 1) :
      (∑ x, (z x)^2) ≤ N := hcount ▸ Finset.sum_le_sum fun x _ => hz x
  have h₁ : (∑ i, ∑ x, (g i x)^2) ≤ (n : ℝ)*N := by
    calc
      _ ≤ ∑ _i : Fin n, N := Finset.sum_le_sum fun i _ => bound (g i) (hg₁ i)
      _ = _ := by simp
  have hH : (∑ x, (H x)^2) ≤ ((n : ℝ)+K)*N := by
    dsimp only [H]
    rw [add_mul]
    exact (dfEnergyBound g hg).trans (add_le_add h₁ hE)
  have hdot : (∑ i, ∑ x, g i x * vcSlope f i x) = ∑ x, f x * H x := by
    calc
      _ = ∑ i, ∑ x, cubeCoord x i * g i x * f x := by
        apply Finset.sum_congr rfl
        intro i _
        exact (dfIBP i f (g i) (hg i)).symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [H]
        rw [mul_comm (f x), Finset.sum_mul]
  have cs : (∑ x, f x * H x)^2 ≤ (∑ x, (f x)^2) * ∑ x, (H x)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hs : (∑ x, f x * H x)^2 ≤ (Real.sqrt ((n : ℝ)+K) * N)^2 := by
    calc
      _ ≤ _ := cs
      _ ≤ N * (((n : ℝ)+K)*N) := mul_le_mul (bound f hf) hH
        (Finset.sum_nonneg fun x _ => sq_nonneg _) hN.le
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hdot]
  apply (div_le_iff₀ hN).2
  exact (le_abs_self _).trans (by
    simpa only [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN.le)] using
      (sq_le_sq.mp hs))

private noncomputable def dfClip (z : ℝ) : ℝ := max (-1) (min 1 z)

private theorem dfClipOdd (z : ℝ) : dfClip (-z) = -dfClip z := by
  simp only [dfClip, max_def, min_def]
  split_ifs <;> linarith

private theorem dfClipSq (z : ℝ) : (dfClip z)^2 ≤ 1 := by
  have hl : -1 ≤ dfClip z := le_max_left _ _
  have hu : dfClip z ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

private theorem dfClipLip (s t : ℝ) : |dfClip s - dfClip t| ≤ |s-t| := by
  have hp := le_abs_self (s-t)
  have hm := neg_abs_le (s-t)
  have hn := abs_nonneg (s-t)
  rw [abs_le]
  constructor <;> simp only [dfClip, max_def, min_def] <;> split_ifs <;> linarith

private theorem dfClipSlope {n : ℕ} (u : Cube n → ℝ) (r : ℝ) (j : Fin n) (x : Cube n) :
    (vcSlope (fun y => dfClip (u y / r)) j x)^2 ≤ (vcSlope u j x)^2 / r^2 := by
  have hs (v : Cube n → ℝ) : (vcSlope v j x)^2 = (v x-v (flipAt j x))^2 / 4 := by
    cases hx : x j <;> simp [vcSlope, cubeCoord, hx] <;> ring
  have h := pow_le_pow_left₀ (abs_nonneg _) (dfClipLip (u x/r) (u (flipAt j x)/r)) 2
  rw [sq_abs, sq_abs, ← sub_div, div_pow] at h
  rw [hs, hs]
  calc
    _ ≤ ((u x-u (flipAt j x))^2 / r^2) / 4 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

private theorem dfSoftEdge (a b s r : ℝ) (hs : s = 1 ∨ s = -1) (hr : 0 < r) :
    (if thresholdSign a ≠ thresholdSign b then min 1 (|s*(a-b)/2|/r) else 0) =
      dfClip ((s*(a-b)/2)/r) * (s*(thresholdSign a-thresholdSign b)/2) := by
  suffices h : (if thresholdSign a ≠ thresholdSign b then min 1 (|(a-b)/2|/r) else 0) =
      dfClip (((a-b)/2)/r) * ((thresholdSign a-thresholdSign b)/2) by
    rcases hs with rfl | rfl
    · simpa only [one_mul] using h
    · simpa only [neg_one_mul, neg_div, abs_neg, dfClipOdd, neg_mul_neg] using h
  have pos (z : ℝ) (hz : 0 ≤ z) : dfClip (z/r) = min 1 (z/r) :=
    max_eq_right ((by norm_num : (-1 : ℝ) ≤ 0).trans (le_min zero_le_one (div_nonneg hz hr.le)))
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [thresholdSign, ha, hb]
  · have ht : 0 ≤ (a-b)/2 := by linarith
    rw [abs_of_nonneg ht, pos _ ht]
    norm_num [thresholdSign, ha, hb]
  · have ht : (a-b)/2 ≤ 0 := by linarith
    have hc := pos (-((a-b)/2)) (neg_nonneg.mpr ht)
    simp only [neg_div, dfClipOdd] at hc
    have he : dfClip (((a-b)/2)/r) = -min 1 (-(((a-b)/2)/r)) := by
      linarith only [hc]
    rw [abs_of_nonpos ht, neg_div, he]
    norm_num [thresholdSign, ha, hb]
  · simp [thresholdSign, ha, hb]

theorem curvatureWeightedBudget {n : ℕ} (q : Cube n → ℝ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (K : ℝ) (hK : 0 ≤ K)
    (hcurv : (∑ i, ∑ j, ∑ x, (vcSlope (vcSlope q i) j x)^2 / (r i)^2) ≤
      K * (2 : ℝ)^n) :
    (∑ i, ∑ x, if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x))
      then min 1 (|vcSlope q i x| / r i) else 0) / (2 : ℝ)^n ≤
      Real.sqrt ((n : ℝ)+K) := by
  let f (x : Cube n) := thresholdSign (q x)
  let g (i : Fin n) (x : Cube n) := dfClip (vcSlope q i x / r i)
  have he (i : Fin n) (x : Cube n) :
      (if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x))
      then min 1 (|vcSlope q i x| / r i) else 0) = g i x * vcSlope f i x := by
    apply dfSoftEdge
    · cases hx : x i <;> simp [cubeCoord, hx]
    · exact hr i
  simp_rw [he]
  apply cubeDirichletFluxBudget f g K hK
  · intro x
    dsimp only [f, thresholdSign]
    split_ifs <;> norm_num
  · intro i x
    have hback : vcSlope q i (flipAt i x) = vcSlope q i x := by
      simp only [vcSlope, dfBack, dfNeg]
      ring
    simp only [g, hback]
  · intro i x
    exact dfClipSq _
  · refine le_trans ?_ hcurv
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun x _ => dfClipSlope (vcSlope q i) (r i) j x

theorem curvatureWeightedSensitivity {n : ℕ} (q : Cube n → ℝ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i)
    (hcurv : ∀ i, (∑ j, ∑ x, (vcSlope (vcSlope q i) j x)^2) ≤
      (2 : ℝ)^n * (r i)^2) :
    (∑ i, ∑ x, if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x))
      then min 1 (|vcSlope q i x| / r i) else 0) / (2 : ℝ)^n ≤
      Real.sqrt (2*(n : ℝ)) := by
  rw [two_mul]
  apply curvatureWeightedBudget q r hr (n : ℝ) (by positivity)
  calc
    _ ≤ ∑ _i : Fin n, (2 : ℝ)^n := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = (∑ j, ∑ x, (vcSlope (vcSlope q i) j x)^2) / (r i)^2 := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
        _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos (hr i))).2 (hcurv i)
    _ = _ := by simp

private theorem dfSideError (a b s r t : ℝ) (hs : s = 1 ∨ s = -1)
    (hr : 0 < r) (ht : t = 1 ∨ t = -1) :
    (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) ≤
    (if thresholdSign a ≠ thresholdSign b then min 1 (|s*(a-b)/2|/r) else 0) +
    ((if thresholdSign a = t ∧ |a| < 2*r then 1 else 0) +
     (if thresholdSign b = t ∧ |b| < 2*r then 1 else 0)) := by
  have hab : |s*(a-b)/2| = |a-b|/2 := by
    rw [abs_div, abs_mul]
    rcases hs with rfl | rfl <;> norm_num
  rw [hab]
  by_cases h : thresholdSign a ≠ thresholdSign b
  · simp only [if_pos h]
    by_cases hl : 1 ≤ |a-b|/2/r
    · rw [min_eq_left hl]
      split_ifs <;> norm_num
    · have hsmall : |a-b| < 2*r := by
        have hc := (div_lt_iff₀ hr).mp (lt_of_not_ge hl)
        linarith only [hc]
      have hsep : |a-b| = |a|+|b| := by
        by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
        · simp [thresholdSign, ha, hb] at h
        · rw [abs_of_nonneg (by linarith : 0 ≤ a-b), abs_of_nonneg ha,
            abs_of_nonpos (by linarith : b ≤ 0)]
          ring
        · rw [abs_of_nonpos (by linarith : a-b ≤ 0), abs_of_nonpos (by linarith : a ≤ 0),
            abs_of_nonneg hb]
          ring
        · simp [thresholdSign, ha, hb] at h
      have ha' : |a| < 2*r := by linarith only [hsmall, hsep, abs_nonneg b]
      have hb' : |b| < 2*r := by linarith only [hsmall, hsep, abs_nonneg a]
      have hcover : (1 : ℝ) ≤ (if thresholdSign a = t then 1 else 0) +
          (if thresholdSign b = t then 1 else 0) := by
        by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> rcases ht with rfl | rfl <;>
          norm_num [thresholdSign, ha, hb] at h ⊢
      simp only [ha', hb', and_true]
      exact hcover.trans (le_add_of_nonneg_left (le_min zero_le_one (by positivity)))
  · simp only [if_neg h, zero_add]
    split_ifs <;> norm_num

-- The exceptional vertices may be counted on whichever side of the threshold
-- is cheaper, separately for each coordinate. In particular a tie atom need
-- not be counted when the negative side is chosen.
theorem curvatureSlabSensitivity {n : ℕ} (q : Cube n → ℝ) (r side : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, side i = 1 ∨ side i = -1)
    (K : ℝ) (hK : 0 ≤ K)
    (hcurv : (∑ i, ∑ j, ∑ x, (vcSlope (vcSlope q i) j x)^2 / (r i)^2) ≤
      K * (2 : ℝ)^n) :
    averageSensitivity (fun x => thresholdSign (q x)) ≤
      Real.sqrt ((n : ℝ)+K) +
      2 * (∑ i, ∑ x, if thresholdSign (q x) = side i ∧ |q x| < 2*r i
        then (1 : ℝ) else 0) / (2 : ℝ)^n := by
  classical
  let N := (2 : ℝ)^n
  let f (x : Cube n) := thresholdSign (q x)
  let U (i : Fin n) (x : Cube n) : ℝ := if f x ≠ f (flipAt i x) then 1 else 0
  let V (i : Fin n) (x : Cube n) : ℝ :=
    if f x ≠ f (flipAt i x) then min 1 (|vcSlope q i x|/r i) else 0
  let T (i : Fin n) (x : Cube n) : ℝ := if f x = side i ∧ |q x| < 2*r i then 1 else 0
  have hN : 0 < N := by dsimp [N]; positivity
  have hcount (i : Fin n) : ((sensitiveVertices f i).card : ℝ) = ∑ x, U i x := by
    dsimp only [U]
    first
    | solve | simp [sensitiveVertices]
    | rw [← Finset.sum_filter]
      simp [sensitiveVertices]
  have hI : averageSensitivity f = (∑ i, ∑ x, U i x)/N := by
    simp only [averageSensitivity, hcount, N, div_eq_mul_inv, Finset.sum_mul]
  have hpoint (i : Fin n) (x : Cube n) : U i x ≤ V i x + (T i x + T i (flipAt i x)) := by
    exact dfSideError (q x) (q (flipAt i x)) (cubeCoord x i) (r i) (side i)
      (by cases hx : x i <;> simp [cubeCoord, hx]) (hr i) (hs i)
  have hrow (i : Fin n) : (∑ x, U i x) ≤ (∑ x, V i x) + ((∑ x, T i x) + ∑ x, T i x) := by
    let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, dfBack i, dfBack i⟩
    have he : (∑ x, T i (flipAt i x)) = ∑ x, T i x := e.sum_comp (T i)
    simpa only [Finset.sum_add_distrib, he] using
      (Finset.sum_le_sum (s := Finset.univ) fun x _ => hpoint i x)
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  simp only [Finset.sum_add_distrib] at total
  have hw : (∑ i, ∑ x, V i x)/N ≤ Real.sqrt ((n : ℝ)+K) :=
    curvatureWeightedBudget q r hr K hK hcurv
  change averageSensitivity f ≤ Real.sqrt ((n : ℝ)+K) + 2*(∑ i, ∑ x, T i x)/N
  rw [hI]
  calc
    _ ≤ ((∑ i, ∑ x, V i x) + ((∑ i, ∑ x, T i x) + ∑ i, ∑ x, T i x))/N :=
      div_le_div_of_nonneg_right total hN.le
    _ = (∑ i, ∑ x, V i x)/N + 2*(∑ i, ∑ x, T i x)/N := by ring
    _ ≤ _ := add_le_add hw le_rfl
```
