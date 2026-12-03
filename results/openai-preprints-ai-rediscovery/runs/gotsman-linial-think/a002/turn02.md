```lean
theorem block_abs_unate_flux_of_coarse
    {n : ℕ} (z : Cube n → ℝ) (hz : Monotone z)
    (F : ℝ → ℝ) (hF : Monotone F)
    (μ δ Q : ℝ) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hstep : ∀ t : ℝ, F (t + δ) - F t ≤ Q)
    (hvar : (∑ x : Cube n, (z x - μ)^2) ≤ (2 : ℝ)^n * δ^2) :
    (∑ i : Fin n, ∑ x : Cube n,
      |F (abs (z x)) - F (abs (z (flipAt i x)))|) / (2 : ℝ)^n ≤
        8 * Q * Real.sqrt (n : ℝ) := by
  classical
  let G (t : ℝ) := if 0 ≤ t then F t - F 0 else F 0 - F (-t)
  have gabs (t : ℝ) : |G t| = F (abs t) - F 0 := by
    by_cases ht : 0 ≤ t
    · simp only [G, if_pos ht, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (hF ht))]
    · have h := hF (show 0 ≤ -t by linarith)
      simp only [G, if_neg ht, abs_of_neg (lt_of_not_ge ht),
        abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  have gm : Monotone G := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · simp only [G, if_pos hu, if_pos (hu.trans huv)]
      linarith [hF huv]
    · by_cases hv : 0 ≤ v
      · simp only [G, if_neg hu, if_pos hv]
        linarith [hF hv, hF (show 0 ≤ -u by linarith)]
      · simp only [G, if_neg hu, if_neg hv]
        linarith [hF (neg_le_neg huv)]
  have gs (u : ℝ) : G (u + δ) - G u ≤ 2 * Q := by
    by_cases hu : 0 ≤ u
    · simp only [G, if_pos hu, if_pos (show 0 ≤ u + δ by linarith)]
      linarith [hstep u]
    · by_cases hv : 0 ≤ u + δ
      · simp only [G, if_pos hv, if_neg hu]
        have h₀ := hstep 0
        rw [zero_add] at h₀
        linarith [hF (show u + δ ≤ δ by linarith), hF (show -u ≤ δ by linarith)]
      · simp only [G, if_neg hu, if_neg hv]
        have h := hstep (-(u + δ))
        rw [show -(u + δ) + δ = -u by ring] at h
        linarith
  have steps (u : ℝ) (m : ℕ) :
      G (u + (m : ℝ) * δ) - G u ≤ (m : ℝ) * (2 * Q) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, show u + ((m : ℝ) + 1) * δ = (u + m * δ) + δ by ring]
      linarith only [ih, gs (u + m * δ)]
  have forward {u v : ℝ} (h : u ≤ v) :
      G v - G u ≤ 2 * Q * (1 + (v-u)/δ) := by
    let m := ⌊(v-u)/δ⌋₊
    have hlo : (m : ℝ) ≤ (v-u)/δ :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr h) hδ.le)
    have hhi : (v-u)/δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hv : v ≤ u + ((m : ℝ) + 1) * δ := by
      linarith only [(div_lt_iff₀ hδ).mp hhi]
    have hs := steps u (m+1)
    rw [Nat.cast_succ] at hs
    calc
      G v - G u ≤ G (u + ((m : ℝ) + 1) * δ) - G u := sub_le_sub_right (gm hv) _
      _ ≤ ((m : ℝ) + 1) * (2 * Q) := hs
      _ = 2 * Q * (1 + (m : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hlo) (by positivity)
  have modulus (u v : ℝ) :
      |G u - G v| ≤ 2 * Q * (1 + |(u-v)/δ|) := by
    rcases le_total u v with h | h
    · simpa only [abs_div, abs_of_pos hδ, abs_of_nonpos (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr (gm h)), neg_sub] using forward h
    · simpa only [abs_div, abs_of_pos hδ, abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr (gm h))] using forward h
  let N : ℝ := (2 : ℝ)^n
  have hN : 0 < N := by dsimp [N]; positivity
  have hcard : (Fintype.card (Cube n) : ℝ) = N := by simp [Cube, N]
  let D (x : Cube n) := (z x - μ)/δ
  let B (x : Cube n) := G (z x) - G μ
  have hD : (∑ x : Cube n, (D x)^2) ≤ N := by
    simp only [D, div_pow, ← Finset.sum_div]
    exact (div_le_iff₀ (show 0 < δ^2 by positivity)).mpr hvar
  have hB (x : Cube n) : (B x)^2 ≤ 8 * Q^2 * (1 + (D x)^2) := by
    have hb : |B x| ≤ 2 * Q * (1 + |D x|) := modulus (z x) μ
    have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hs
    calc
      _ ≤ _ := hs
      _ ≤ 8 * Q^2 * (1 + |D x|^2) := by
        nlinarith only [mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - |D x|))]
      _ = _ := by rw [sq_abs]
  have hBsum : (∑ x : Cube n, (B x)^2) ≤ 16 * Q^2 * N := calc
    _ ≤ ∑ x : Cube n, 8 * Q^2 * (1 + (D x)^2) :=
      Finset.sum_le_sum fun x _ => hB x
    _ = 8 * Q^2 * (N + ∑ x : Cube n, (D x)^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    _ ≤ 8 * Q^2 * (N + N) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl N) hD) (by positivity)
    _ = _ := by ring
  have bm : Monotone B := fun _ _ h => sub_le_sub_right (gm (hz h)) _
  have orient (i : Fin n) (x : Cube n) :
      |B x - B (flipAt i x)| =
        B x * cubeCoord x i - B (flipAt i x) * cubeCoord x i := by
    cases hx : x i with
    | false =>
      have h : x ≤ flipAt i x := by
        intro j
        by_cases hj : j = i
        · subst j; simp [flipAt, hx]
        · simp [flipAt, hj]
      rw [abs_of_nonpos (sub_nonpos.mpr (bm h))]
      simp [cubeCoord, hx] <;> ring
    | true =>
      have h : flipAt i x ≤ x := by
        intro j
        by_cases hj : j = i
        · subst j; simp [flipAt, hx]
        · simp [flipAt, hj]
      rw [abs_of_nonneg (sub_nonneg.mpr (bm h))]
      simp [cubeCoord, hx]
  have flip_inv (i : Fin n) (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases hj : j = i
    · subst j; simp [flipAt]
    · simp [flipAt, hj]
  have flip_neg (i : Fin n) (x : Cube n) :
      cubeCoord (flipAt i x) i = -cubeCoord x i := by
    cases hx : x i <;> simp [cubeCoord, flipAt, hx]
  have paired (i : Fin n) :
      (∑ x : Cube n, |B x - B (flipAt i x)|) =
        2 * ∑ x : Cube n, B x * cubeCoord x i := by
    let e : Cube n ≃ Cube n :=
      { toFun := flipAt i, invFun := flipAt i,
        left_inv := flip_inv i, right_inv := flip_inv i }
    have he := e.sum_comp (fun x : Cube n => B x * cubeCoord x i)
    change (∑ x : Cube n, B (flipAt i x) * cubeCoord (flipAt i x) i) =
      (∑ x : Cube n, B x * cubeCoord x i) at he
    simp only [flip_neg, mul_neg, Finset.sum_neg_distrib] at he
    simp_rw [orient]
    rw [Finset.sum_sub_distrib]
    linarith only [he]
  have edge (i : Fin n) (x : Cube n) :
      |F (abs (z x)) - F (abs (z (flipAt i x)))| ≤ |B x - B (flipAt i x)| := by
    let y := flipAt i x
    change |F (abs (z x)) - F (abs (z y))| ≤ |B x - B y|
    calc
      _ = |abs (G (z x)) - abs (G (z y))| := by
        simp only [gabs]; congr 1 <;> ring
      _ ≤ |G (z x) - G (z y)| := by
        have h₁ := abs_add_le (G (z x) - G (z y)) (G (z y))
        have h₂ := abs_add_le (G (z y) - G (z x)) (G (z x))
        rw [sub_add_cancel] at h₁ h₂
        rw [abs_sub_comm (G (z y)) (G (z x))] at h₂
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = _ := by dsimp only [B]; congr 1 <;> ring
  let S (x : Cube n) := ∑ i : Fin n, cubeCoord x i
  have hS : (∑ x : Cube n, (S x)^2) = N * (n : ℝ) := by
    have h : (∑ x : Cube n, (S x)^2) / N = (n : ℝ) := by
      simpa [blockMoment, S, N] using (block_even_moments n).1 (0 : ℝ)
    linarith only [(div_eq_iff hN.ne').mp h]
  let v := ∑ x : Cube n, B x * S x
  have hv : v^2 ≤ (4 * Q * Real.sqrt (n : ℝ) * N)^2 := calc
    _ ≤ (∑ x : Cube n, (B x)^2) * ∑ x : Cube n, (S x)^2 := by
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (16 * Q^2 * N) * (N * (n : ℝ)) := by
      rw [hS]
      exact mul_le_mul_of_nonneg_right hBsum (by positivity)
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
  have hvabs : |v| ≤ 4 * Q * Real.sqrt (n : ℝ) * N := by
    simpa only [Real.sqrt_sq_eq_abs,
      abs_of_nonneg (show 0 ≤ 4 * Q * Real.sqrt (n : ℝ) * N by positivity)]
      using Real.sqrt_le_sqrt hv
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ i : Fin n, ∑ x : Cube n, |B x - B (flipAt i x)| :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => edge i x
    _ = ∑ i : Fin n, 2 * ∑ x : Cube n, B x * cubeCoord x i :=
      Finset.sum_congr rfl fun i _ => paired i
    _ = 2 * v := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [v, S, Finset.mul_sum]
    _ ≤ _ := by linarith only [(le_abs_self v).trans hvabs]
```
