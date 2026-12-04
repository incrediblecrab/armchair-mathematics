```lean
theorem tetra_middle_diagonal_bounded_density_defect
    (M q : ℝ) (hM : 0 < M) (hq : 0 ≤ q)
    (htail : q / M ≤ 1 / 2) (hcut : q * (1 - q / M) ≤ 1 / 2)
    (μ : ℝ → ℝ → Measure ℝ)
    (hcap : ∀ s d l r : ℝ, μ s d (Icc l r) ≤ ENNReal.ofReal (M * (r - l))) :
    let G (s d : ℝ) := (μ s d (Icc
      (max (-(1-s)/2) (-s/2-d)) (min ((1-s)/2) (s/2-d)))).toReal
    let m (s : ℝ) := ∫ d : ℝ in (-(1/2 : ℝ))..(1/2), G s d
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ l r, IntervalIntegrable (G s) volume l r) →
    (∀ l r, IntervalIntegrable m volume l r) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ d ∈ Icc (-(1/2 : ℝ)) (1/2), G s d ≤ q) →
    (∀ s ∈ Icc (0 : ℝ) 1, m s ≤ min s (1-s)) →
    (∫ s : ℝ in 0..1, m s) ≤ 1/4 - (1/2 - q * (1 - q/M))^2 := by
  intro G m hGi hmi hdiag hedge
  have affine (l r A B : ℝ) :
      (∫ x : ℝ in l..r, A + B*x) = (r-l)*(A + B*(l+r)/2) := by
    calc
      _ = (∫ x : ℝ in l..r, A + B*x^1) := by simp only [pow_one]
      _ = _ := by
        simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
          [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
           intervalIntegral.integral_const, smul_eq_mul, integral_pow] <;> norm_num <;> ring
  have price (F : ℝ → ℝ) (hi : ∀ l r, IntervalIntegrable F volume l r)
      (a b c d A B C E J L : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
      (h₀ : ∀ x ∈ Icc a b, F x ≤ A+B*x)
      (h₁ : ∀ x ∈ Icc b c, F x ≤ C+E*x)
      (h₂ : ∀ x ∈ Icc c d, F x ≤ J+L*x) :
      (∫ x : ℝ in a..d, F x) ≤
        (b-a)*(A+B*(a+b)/2) + (c-b)*(C+E*(b+c)/2) + (d-c)*(J+L*(c+d)/2) := by
    have piece (l r u v : ℝ) (hlr : l ≤ r) (H : ∀ x ∈ Icc l r, F x ≤ u+v*x) :
        (∫ x : ℝ in l..r, F x) ≤ (r-l)*(u+v*(l+r)/2) := by
      calc
        _ ≤ (∫ x : ℝ in l..r, u+v*x) :=
          intervalIntegral.integral_mono_on hlr (hi l r)
            ((show Continuous (fun x : ℝ => u+v*x) by fun_prop).intervalIntegrable _ _) H
        _ = _ := affine l r u v
    have H := add_le_add (add_le_add (piece a b A B hab h₀) (piece b c C E hbc h₁))
      (piece c d J L hcd h₂)
    rw [intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c),
      intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c d)] at H
    exact H
  have chord (s d a b : ℝ) (hab : a ≤ b)
      (hl : a ≤ max (-(1-s)/2) (-s/2-d)) (hr : min ((1-s)/2) (s/2-d) ≤ b) :
      G s d ≤ M*(b-a) := by
    have inc : Icc (max (-(1-s)/2) (-s/2-d)) (min ((1-s)/2) (s/2-d)) ⊆ Icc a b :=
      fun x hx => ⟨hl.trans hx.1, hx.2.trans hr⟩
    calc
      G s d ≤ (ENNReal.ofReal (M*(b-a))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono inc).trans (hcap s d a b))
      _ = _ := ENNReal.toReal_ofReal (mul_nonneg hM.le (sub_nonneg.mpr hab))
  let t := q/M
  let r := 1/2-t
  let B := q*(1-t)
  have ht₀ : 0 ≤ t := div_nonneg hq hM.le
  have ht₁ : t ≤ 1/2 := htail
  have hr₀ : 0 ≤ r := sub_nonneg.mpr ht₁
  have hr₁ : r ≤ 1/2 := sub_le_self _ ht₀
  have hB₀ : 0 ≤ B := mul_nonneg hq (by linarith only [ht₁] : 0 ≤ 1-t)
  have hB₁ : B ≤ 1/2 := hcut
  have hMt : M*t = q := (mul_comm M t).trans (div_mul_cancel₀ q hM.ne')
  have hmB (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : m s ≤ B := by
    have left (d : ℝ) (hd : d ∈ Icc (-(1/2 : ℝ)) (-r)) : G s d ≤ M/2 + M*d := by
      have H := chord s d (-s/2-d) ((1-s)/2) (by linarith only [hd.1])
        (le_max_right _ _) (min_le_left _ _)
      nlinarith only [H]
    have right (d : ℝ) (hd : d ∈ Icc r (1/2 : ℝ)) : G s d ≤ M/2 + (-M)*d := by
      have H := chord s d (-(1-s)/2) (s/2-d) (by linarith only [hd.2])
        (le_max_left _ _) (min_le_right _ _)
      nlinarith only [H]
    have mid (d : ℝ) (hd : d ∈ Icc (-r) r) : G s d ≤ q+0*d := by
      rw [zero_mul, add_zero]
      exact hdiag s hs d ⟨by linarith only [hd.1, hr₁], hd.2.trans hr₁⟩
    have H := price (G s) (hGi s hs) (-(1/2)) (-r) r (1/2) (M/2) M q 0 (M/2) (-M)
      (by linarith only [hr₁]) (by linarith only [hr₀]) hr₁ left mid right
    change (∫ d : ℝ in (-(1/2 : ℝ))..(1/2), G s d) ≤ B
    apply H.trans
    have he : M*t^2 = q*t := by rw [sq, ← mul_assoc, hMt]
    dsimp only [B, r]
    nlinarith only [he]
  have low (s : ℝ) (hs : s ∈ Icc 0 B) : m s ≤ 0+1*s := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith only [hs.2, hB₁]⟩
    simpa only [one_mul, zero_add] using (hedge s hs').trans (min_le_left _ _)
  have high (s : ℝ) (hs : s ∈ Icc (1-B) 1) : m s ≤ 1+(-1)*s := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hs.1, hB₁], hs.2⟩
    simpa only [neg_one_mul, sub_eq_add_neg] using (hedge s hs').trans (min_le_right _ _)
  have middle (s : ℝ) (hs : s ∈ Icc B (1-B)) : m s ≤ B+0*s := by
    rw [zero_mul, add_zero]
    exact hmB s ⟨hB₀.trans hs.1, by linarith only [hs.2, hB₀]⟩
  have H := price m hmi 0 B (1-B) 1 0 1 B 0 1 (-1) hB₀
    (by linarith only [hB₁]) (by linarith only [hB₀]) low middle high
  change (∫ s : ℝ in 0..1, m s) ≤ 1/4 - (1/2-B)^2
  nlinarith only [H]
```
