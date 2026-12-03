```lean
open MeasureTheory Set

theorem block_cpow_deriv {x : ℝ} (hx : 0 < x) (p : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ p) (p * (x : ℂ) ^ (p - 1)) x := by
  have hx' : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  suffices H : HasDerivAt (fun z : ℂ => z ^ p) (p * (x : ℂ) ^ (p - 1)) (x : ℂ) from
    H.comp_ofReal
  exact (Complex.hasStrictDerivAt_cpow_const hx').hasDerivAt

theorem block_double_integral {f g h : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x ≥ a, HasDerivAt f (g x) x)
    (hg : ∀ x ≥ a, HasDerivAt g (h x) x)
    (hh : ∀ x ≥ a, ContinuousAt h x) :
    f a - 2 * f (a + 1) + f (a + 2) =
      ∫ x in a..a + 1, ∫ y in x..x + 1, h y := by
  have hmem {x y : ℝ} (hy : y ∈ uIcc x (x + 1)) : x ≤ y := by
    rw [uIcc_of_le (by linarith)] at hy
    exact hy.1
  have inner (x : ℝ) (hx : a ≤ x) :
      (∫ y in x..x + 1, h y) = g (x + 1) - g x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun y hy => hg y (hx.trans (hmem hy))
    · apply ContinuousOn.intervalIntegrable
      exact fun y hy => (hh y (hx.trans (hmem hy))).continuousWithinAt
  have shift (x : ℝ) : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have translated {v : ℝ → ℂ} {c : ℂ} {x : ℝ} (hv : HasDerivAt v c (x + 1)) :
      HasDerivAt (fun t => v (t + 1)) c x := by
    simpa only [Function.comp_def, one_smul] using hv.scomp x (shift x)
  have hd (x : ℝ) (hx : a ≤ x) :
      HasDerivAt (fun t => f (t + 1) - f t) (g (x + 1) - g x) x :=
    (translated (x := x) (hf (x + 1) (by linarith))).sub (hf x hx)
  have hc : ContinuousOn (fun x => g (x + 1) - g x) (uIcc a (a + 1)) := by
    intro x hx
    have H := hmem hx
    exact ((translated (x := x) (hg (x + 1) (by linarith))).continuousAt.sub
      (hg x H).continuousAt).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := a + 1) (fun x hx => hd x (hmem hx)) hc.intervalIntegrable
  calc
    _ = (f ((a + 1) + 1) - f (a + 1)) - (f (a + 1) - f a) := by
      rw [show (a + 1) + 1 = a + 2 by ring]; ring
    _ = ∫ x in a..a + 1, (g (x + 1) - g x) := he.symm
    _ = _ := intervalIntegral.integral_congr (fun x hx => (inner x (hmem hx)).symm)

theorem block_double_integral_bound {a C : ℝ} {h : ℝ → ℂ}
    (H : ∀ y ≥ a, ‖h y‖ ≤ C) :
    ‖∫ x in a..a + 1, ∫ y in x..x + 1, h y‖ ≤ C := by
  have step {t : ℝ} {v : ℝ → ℂ} (hv : ∀ y ≥ t, ‖v y‖ ≤ C) :
      ‖∫ y in t..t + 1, v y‖ ≤ C := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t) (b := t + 1) (f := v) (C := C) (fun y hy => hv y (by
        rw [uIoc_of_le (by linarith)] at hy
        exact hy.1.le))
    simpa using hi
  exact step (fun x hx => step (fun y hy => H y (hx.trans hy)))

noncomputable def blockDiff (s : ℂ) (a : ℝ) : ℂ :=
  (a : ℂ) ^ (-s) - 2 * ((a + 1 : ℝ) : ℂ) ^ (-s) + ((a + 2 : ℝ) : ℂ) ^ (-s)

theorem block_cpow_norm {a : ℝ} (ha : 1 ≤ a) (s : ℂ) (hs : 0 ≤ s.re + 2) :
    ‖blockDiff s a‖ ≤ ‖s * (s + 1)‖ * a ^ (-s.re - 2) := by
  let f := fun t : ℝ => (t : ℂ) ^ (-s)
  let g := fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)
  let h := fun t : ℝ => (s * (s + 1)) * (t : ℂ) ^ (-s - 2)
  have pos (x : ℝ) (hx : a ≤ x) : 0 < x := by linarith
  have hf (x : ℝ) (hx : a ≤ x) : HasDerivAt f (g x) x := block_cpow_deriv (pos x hx) _
  have hg (x : ℝ) (hx : a ≤ x) : HasDerivAt g (h x) x := by
    have hd := (block_cpow_deriv (pos x hx) (-s - 1)).const_mul (-s)
    convert hd using 1 <;> dsimp [h, g] <;> ring_nf
  have hh (x : ℝ) (hx : a ≤ x) : ContinuousAt h x :=
    continuousAt_const.mul (block_cpow_deriv (pos x hx) (-s - 2)).continuousAt
  change ‖f a - 2 * f (a + 1) + f (a + 2)‖ ≤ _
  rw [block_double_integral hf hg hh]
  apply block_double_integral_bound
  intro y hy
  dsimp only [h]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (pos y hy),
    show (-s - 2).re = -s.re - 2 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (pos a le_rfl) hy (by linarith)) (norm_nonneg _)

theorem block_deriv_factor_bound {s : ℂ}
    (hl : 1 / 2 ≤ s.re) (hu : s.re ≤ 3 / 4) (ht : |s.im| ≤ 2) :
    ‖s * (s + 1)‖ ≤ 6 := by
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  have hr : s.re * s.re ≤ 9 / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 3 / 4 + s.re by linarith)]
  have hi : s.im * s.im ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htu) (show 0 ≤ 2 + s.im by linarith)]
  have h₁ : ‖s‖ ≤ 9 / 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  have h₂ : ‖s + 1‖ ≤ 8 / 3 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    nlinarith
  rw [norm_mul]
  calc
    _ ≤ (9 / 4 : ℝ) * (8 / 3) := mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)
    _ = 6 := by norm_num

theorem block_tail_step {x : ℝ} (hx : 0 < x) :
    6 * (x + 4) ^ (-5 / 2 : ℝ) ≤ x ^ (-3 / 2 : ℝ) - (x + 4) ^ (-3 / 2 : ℝ) := by
  let f := fun t : ℝ => t ^ (-3 / 2 : ℝ)
  let g := fun t : ℝ => (-3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ)
  have hd (t : ℝ) (ht : x ≤ t) : HasDerivAt f (g t) t := by
    simpa only [f, g, show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num] using
      (Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ)) (Or.inl (ne_of_gt (hx.trans_le ht))))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g
    (show x < x + 4 by linarith) (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => hd t ht.1.le)
  dsimp only [f, g] at he
  rw [show x + 4 - x = 4 by ring] at he
  have hm := Real.rpow_le_rpow_of_nonpos (hx.trans ht.1) ht.2.le
    (show (-5 / 2 : ℝ) ≤ 0 by norm_num)
  linarith

theorem block16_numeric_bound :
    6 * ((65 : ℝ) ^ (-5 / 2 : ℝ) + 65 ^ (-3 / 2 : ℝ) / 6) < 1 / 400 := by
  have h : (8 : ℝ) ≤ Real.sqrt 65 := calc
    (8 : ℝ) = Real.sqrt 64 := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 65 := by linarith
  rw [show (-5 / 2 : ℝ) = -(1 + (1 + 1 / 2)) by norm_num,
    show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num]
  simp only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 65),
    Real.rpow_add (by norm_num : (0 : ℝ) < 65), Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp [ne_of_gt hp] <;> nlinarith

theorem block_tail_majorant {a : ℝ} (ha : 0 < a) (B : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ B n)
    (hb : ∀ n : ℕ, B n ≤ 6 * (a + 4 * (n : ℝ)) ^ (-5 / 2 : ℝ)) :
    Summable B ∧ ∑' n, B n ≤ 6 * a ^ (-5 / 2 : ℝ) + a ^ (-3 / 2 : ℝ) := by
  let A (n : ℕ) : ℝ := a + 4 * (n : ℝ)
  let T : ℝ := 6 * a ^ (-5 / 2 : ℝ) + a ^ (-3 / 2 : ℝ)
  have hApos (n : ℕ) : 0 < A n := by dsimp [A]; positivity
  have hsucc (n : ℕ) : A (n + 1) = A n + 4 := by simp [A, Nat.cast_add]; ring
  have H (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), B k) ≤ T - (A n) ^ (-3 / 2 : ℝ) := by
    induction n with
    | zero => simpa [T, A] using hb 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := block_tail_step (hApos n)
      rw [← hsucc] at h
      have hb' : B (n + 1) ≤ 6 * (A (n + 1)) ^ (-5 / 2 : ℝ) := hb _
      linarith only [ih, hb', h]
  have hsum (n : ℕ) : ∑ k ∈ Finset.range n, B k ≤ T := by
    cases n with
    | zero =>
      simp only [Finset.sum_range_zero]
      dsimp [T]
      positivity
    | succ n => exact (H n).trans (sub_le_self _ (Real.rpow_nonneg (hApos n).le _))
  exact ⟨summable_of_sum_range_le hn hsum, Real.tsum_le_of_sum_range_le hn hsum⟩

theorem block16_tail {s : ℂ} (hl : 1 / 2 ≤ s.re) (hu : s.re ≤ 3 / 4) (ht : |s.im| ≤ 2) :
    Summable (fun n : ℕ => ‖blockDiff s (65 + 4 * (n : ℝ))‖) ∧
      (∑' n : ℕ, ‖blockDiff s (65 + 4 * (n : ℝ))‖) < 1 / 400 := by
  let A (n : ℕ) : ℝ := 65 + 4 * (n : ℝ)
  have hA (n : ℕ) : 1 ≤ A n := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb (n : ℕ) : ‖blockDiff s (A n)‖ ≤ 6 * (A n) ^ (-5 / 2 : ℝ) := by
    refine (block_cpow_norm (hA n) s (by linarith)).trans ?_
    exact mul_le_mul (block_deriv_factor_bound hl hu ht)
      (Real.rpow_le_rpow_of_exponent_le (hA n) (by linarith))
      (Real.rpow_nonneg (zero_le_one.trans (hA n)) _) (by norm_num)
  obtain ⟨hc, hsum⟩ := block_tail_majorant (a := 65) (by norm_num)
    (fun n => ‖blockDiff s (A n)‖) (fun _ => norm_nonneg _) hb
  exact ⟨hc, hsum.trans_lt (by linarith only [block16_numeric_bound])⟩

theorem block_jump_combine {s : ℂ} (hs : s ≠ 1) :
    3 * ZMod.LFunction (fun j : ZMod 2 =>
        (2 : ℂ)⁻¹ - (if j = 0 then (1 : ℂ) else 0)) s -
    2 * ZMod.LFunction (fun j : ZMod 4 =>
        (4 : ℂ)⁻¹ - (if j = 0 then (1 : ℂ) else 0)) s =
    (1 - 3 * (2 : ℂ) ^ (-s) + 2 * (4 : ℂ) ^ (-s)) * riemannZeta s := by
  rw [residueJump_LFunction (k := 2) hs, residueJump_LFunction (k := 4) hs]
  norm_num <;> ring

theorem block_jump_weights (n : ℕ) :
    3 * ((2 : ℂ)⁻¹ - (if n % 2 = 0 then (1 : ℂ) else 0)) -
    2 * ((4 : ℂ)⁻¹ - (if n % 4 = 0 then (1 : ℂ) else 0)) =
    (if n % 4 = 0 then 0 else if n % 4 = 2 then -2 else 1) := by
  split_ifs <;> norm_num <;> omega
```
