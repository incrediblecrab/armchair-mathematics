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
    norm_num only [Complex.sub_re, Complex.add_re, Complex.ofNat_re]
    linarith
  · change (z + 4 - w).re ≤ 4
    norm_num only [Complex.sub_re, Complex.add_re, Complex.ofNat_re]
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
```
