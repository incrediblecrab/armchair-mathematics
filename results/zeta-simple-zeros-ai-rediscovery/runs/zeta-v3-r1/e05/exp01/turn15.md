```lean
noncomputable def packetBase (a q : ℂ) : ℂ := 1 / 4 + a + q * Complex.I / 2

noncomputable def packetTop (b q : ℂ) (v : ℝ) : ℂ :=
  5 / 4 + b + (q + (v : ℂ)) * Complex.I / 2

theorem packet_disk_geometry {T R v : ℝ} {a b q : ℂ}
    (hT : 32 ≤ T) (hR : 0 ≤ R) (hRv : R * (1 + |v|) ≤ T / 64)
    (ha : ‖a‖ ≤ 1 / 16) (hb : ‖b‖ ≤ 1 / 16)
    (hq : T / 2 ≤ |q.re|) (hQ : ‖q‖ ≤ 3 * T) (hi : |q.im| ≤ R) :
    let z := packetBase a q
    let w := packetTop b q v
    (∀ j : ℕ, z + (j : ℂ) ≠ 0) ∧
    (∀ j : ℕ, max 1 R ≤ ‖w + (j : ℂ)‖) ∧
    1 - R ≤ w.re ∧ -R ≤ z.re ∧
    1 ≤ (z + 4 - w).re ∧ (z + 4 - w).re ≤ 4 ∧
    ‖z - w‖ ≤ 2 + |v| ∧ ‖z‖ ≤ 4 * T := by
  let z := packetBase a q
  let w := packetTop b q v
  have zr : z.re = 1 / 4 + a.re - q.im / 2 := by
    norm_num [z, packetBase, Complex.mul_re]; ring
  have zi : z.im = a.im + q.re / 2 := by
    norm_num [z, packetBase, Complex.mul_im]
  have wr : w.re = 5 / 4 + b.re - q.im / 2 := by
    norm_num [w, packetTop, Complex.mul_re]; ring
  have wi : w.im = b.im + (q.re + v) / 2 := by
    norm_num [w, packetTop, Complex.mul_im]
  obtain ⟨har, har'⟩ := abs_le.mp ((Complex.abs_re_le_norm a).trans ha)
  obtain ⟨hai, hai'⟩ := abs_le.mp ((Complex.abs_im_le_norm a).trans ha)
  obtain ⟨hbr, hbr'⟩ := abs_le.mp ((Complex.abs_re_le_norm b).trans hb)
  obtain ⟨hbi, hbi'⟩ := abs_le.mp ((Complex.abs_im_le_norm b).trans hb)
  obtain ⟨hqi, hqi'⟩ := abs_le.mp hi
  obtain ⟨hqr, hqr'⟩ := abs_le.mp ((Complex.abs_re_le_norm q).trans hQ)
  have hrT : R ≤ T / 64 := by nlinarith [mul_nonneg hR (abs_nonneg v)]
  have nz : z.im ≠ 0 := by
    intro h
    rcases le_total 0 q.re with hsign | hsign
    · rw [abs_of_nonneg hsign] at hq
      linarith
    · rw [abs_of_nonpos hsign] at hq
      linarith
  refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · intro j h
    exact nz (by simpa using congrArg Complex.im h)
  · intro j
    by_cases hr : R ≤ 1 / 8
    · have hlow : 1 ≤ (w + (j : ℂ)).re := by
        simp only [Complex.add_re, Complex.natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      exact (max_le (le_refl 1) (by linarith)).trans (hlow.trans (Complex.re_le_norm _))
    · have hv : |v| ≤ T / 8 := by
        nlinarith only [hRv, mul_nonneg (show 0 ≤ R - 1 / 8 by linarith) (abs_nonneg v), hR]
      have hlarge : T / 8 ≤ |w.im| := by
        rcases le_total 0 q.re with hsign | hsign
        · rw [abs_of_nonneg hsign] at hq
          exact (show T / 8 ≤ w.im by linarith [neg_le_abs v]).trans (le_abs_self _)
        · rw [abs_of_nonpos hsign] at hq
          exact (show T / 8 ≤ -w.im by linarith [le_abs_self v]).trans (neg_le_abs _)
      have hnorm := Complex.abs_im_le_norm (w + (j : ℂ))
      simp only [Complex.add_im, Complex.natCast_im, add_zero] at hnorm
      exact (max_le (by linarith) (by linarith) : max 1 R ≤ T / 8).trans (hlarge.trans hnorm)
  · change 1 ≤ (z + 4 - w).re
    norm_num [Complex.sub_re, Complex.add_re]
    linarith
  · change (z + 4 - w).re ≤ 4
    norm_num [Complex.sub_re, Complex.add_re]
    linarith
  · change ‖z - w‖ ≤ _
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re, Complex.sub_im]
    have hr : |z.re - w.re| ≤ 9 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    have him : |z.im - w.im| ≤ 1 / 8 + |v| / 2 :=
      abs_le.mpr ⟨by linarith [le_abs_self v], by linarith [neg_le_abs v]⟩
    linarith [abs_nonneg v]
  · change ‖z‖ ≤ _
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have hr : |z.re| ≤ 1 + R := abs_le.mpr ⟨by linarith, by linarith⟩
    have him : |z.im| ≤ 1 + 3 * T / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

theorem packet_disk_bound_of_comparisons
    (H : ∀ {w z : ℂ} (M d : ℕ) {Y B : ℝ}, 0 < Y → 0 ≤ B →
      (∀ j < M, z + (j : ℂ) ≠ 0) → (∀ j < M, Y ≤ ‖w + (j : ℂ)‖) →
      1 ≤ (w + (M : ℂ)).re → 0 < (z + (M : ℂ)).re → 1 ≤ (z + (d : ℂ) - w).re →
      1 ≤ B * ‖Complex.Gamma (z + (d : ℂ) - w)‖ →
      ‖Complex.Gamma w‖ ≤ Real.exp (‖z - w‖ / Y) ^ M *
        (B * (‖z + (M : ℂ)‖ + (d : ℝ)) ^ d) * ‖Complex.Gamma z‖)
    {C : ℝ} (hC : 0 ≤ C)
    (HC : ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 4 →
      1 ≤ (C * Real.exp (s.im ^ 2)) * ‖Complex.Gamma s‖)
    {T R v : ℝ} {a b q : ℂ}
    (hT : 32 ≤ T) (hR : 0 ≤ R) (hRv : R * (1 + |v|) ≤ T / 64)
    (ha : ‖a‖ ≤ 1 / 16) (hb : ‖b‖ ≤ 1 / 16)
    (hq : T / 2 ≤ |q.re|) (hQ : ‖q‖ ≤ 3 * T) (hi : |q.im| ≤ R) :
    ‖Complex.Gamma (packetTop b q v) / Complex.Gamma (packetBase a q)‖ ≤
      C * (6 * T) ^ 4 * Real.exp (3 * (2 + |v|) + (2 + |v|) ^ 2) := by
  let z := packetBase a q
  let w := packetTop b q v
  let M := ⌊R⌋₊ + 2
  let Y := max 1 R
  let B := C * Real.exp ((z + 4 - w).im ^ 2)
  obtain ⟨hz, hw, hwR, hzR, hg₁, hg₂, hzw, hzT⟩ :=
    packet_disk_geometry hT hR hRv ha hb hq hQ hi
  change ∀ j : ℕ, z + (j : ℂ) ≠ 0 at hz
  change ∀ j : ℕ, Y ≤ ‖w + (j : ℂ)‖ at hw
  change 1 - R ≤ w.re at hwR
  change -R ≤ z.re at hzR
  change ‖z - w‖ ≤ _ at hzw
  change ‖z‖ ≤ _ at hzT
  have hM : (M : ℝ) = (⌊R⌋₊ : ℝ) + 2 := by simp [M]
  have hM₁ : R < (M : ℝ) := by linarith [Nat.lt_floor_add_one R]
  have hM₂ : (M : ℝ) ≤ R + 2 := by linarith [Nat.floor_le hR]
  have hY₁ : 1 ≤ Y := le_max_left _ _
  have hY₂ : R ≤ Y := le_max_right _ _
  have hY : 0 < Y := by linarith
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
  have hpacket := H (z := z) (w := w) M 4 hY hB (fun j _ => hz j) (fun j _ => hw j)
    (by simp only [Complex.add_re, Complex.natCast_re]; linarith)
    (by simp only [Complex.add_re, Complex.natCast_re]; linarith)
    (by simpa using hg₁) (by simpa [B] using HC _ hg₁ hg₂)
  have he : Real.exp (‖z - w‖ / Y) ^ M ≤ Real.exp (3 * (2 + |v|)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ = ((M : ℝ) * ‖z - w‖) / Y := by ring
      _ ≤ _ := (div_le_iff₀ hY).2 (by
        nlinarith only [mul_le_mul_of_nonneg_right (show (M : ℝ) ≤ 3 * Y by linarith)
          (norm_nonneg (z - w)), mul_le_mul_of_nonneg_left hzw hY.le])
  have him : |(z + 4 - w).im| ≤ 2 + |v| := by
    have hi' := (Complex.abs_im_le_norm (z - w)).trans hzw
    simpa [Complex.sub_im, Complex.add_im] using hi'
  have heB : B ≤ C * Real.exp ((2 + |v|) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him 2
  have hrT : R ≤ T / 64 := by nlinarith [mul_nonneg hR (abs_nonneg v)]
  have hn : ‖z + (M : ℂ)‖ ≤ ‖z‖ + (M : ℝ) := by simpa using norm_add_le z (M : ℂ)
  have hp : (‖z + (M : ℂ)‖ + (4 : ℝ)) ^ 4 ≤ (6 * T) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hG : Complex.Gamma z ≠ 0 :=
    Complex.Gamma_ne_zero (fun j hj => hz j (by rw [hj]; simp))
  change ‖Complex.Gamma w / Complex.Gamma z‖ ≤ _
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hG)).2
  apply hpacket.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  push_cast
  calc
    _ ≤ Real.exp (3 * (2 + |v|)) * (C * Real.exp ((2 + |v|) ^ 2) * (6 * T) ^ 4) :=
      mul_le_mul he (mul_le_mul heB hp (by positivity) (by positivity))
        (mul_nonneg hB (by positivity)) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring
```
