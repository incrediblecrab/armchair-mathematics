```lean
namespace TwoRealSamples

theorem kernel_displacement {x b : ℝ} (y : ℝ) (hx : 1 ≤ x)
    (hb : |b - x| ≤ 1 / 2) :
    |b / (b^2 + y^2) - x / (x^2 + y^2)| ≤ 1 / (x^2 + y^2) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  have hx₀ : 0 < x := by linarith
  have hb₀ : 0 < b := by linarith
  have hX : 0 < x^2 + y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx₀) (sq_nonneg y)
  have hB : 0 < b^2 + y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hb₀) (sq_nonneg y)
  have hxb : x * b ≤ 2 * b^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show x ≤ 2*b by linarith) hb₀.le]
  have hw : |y^2 - x*b| ≤ 2*(b^2 + y^2) := by
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg b, sq_nonneg y, mul_nonneg hx₀.le hb₀.le]
  have hid : b / (b^2 + y^2) - x / (x^2 + y^2) =
      (b-x)*(y^2-x*b) / ((b^2+y^2)*(x^2+y^2)) := by
    field_simp [hB.ne', hX.ne'] <;> ring
  rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hB hX)]
  apply (div_le_iff₀ (mul_pos hB hX)).mpr
  calc
    _ ≤ (1/2 : ℝ)*(2*(b^2+y^2)) := mul_le_mul hb hw (abs_nonneg _) (by norm_num)
    _ = _ := by field_simp [hX.ne'] <;> ring

theorem conjugate_pair_re (s : ℝ) (ρ : ℂ) :
    (((s : ℂ) - ρ)⁻¹ + ((s : ℂ) - (starRingEnd ℂ) ρ)⁻¹).re =
      2 * ((s - ρ.re) / ((s - ρ.re)^2 + ρ.im^2)) := by
  simp [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    pow_two, two_mul, div_eq_mul_inv] <;> ring

theorem paired_displacement {a T : ℝ} (ha : 1 ≤ a) (hT : 1 ≤ T) (ρ : ℂ)
    (hβ₀ : 0 ≤ ρ.re) (hβ₁ : ρ.re ≤ 1) :
    |((((1/2 + a*T : ℝ) : ℂ) - ρ)⁻¹ +
       (((1/2 + a*T : ℝ) : ℂ) - (starRingEnd ℂ) ρ)⁻¹).re -
       (2/T) * (a / (a^2 + (ρ.im/T)^2))| ≤
      (1/(a*T)) * ((2/T) * (a / (a^2 + (ρ.im/T)^2))) := by
  have hx : 1 ≤ a*T := by
    simpa using mul_le_mul ha hT (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ a)
  have ht₀ : 0 < T := by linarith
  have hx₀ : 0 < a*T := by linarith
  have hq : 0 < (a*T)^2 + ρ.im^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hx₀) (sq_nonneg _)
  have hscale : a^2 + (ρ.im/T)^2 = ((a*T)^2 + ρ.im^2)/T^2 := by
    field_simp [ht₀.ne'] <;> ring
  have hs : (2/T) * (a / (a^2 + (ρ.im/T)^2)) =
      2 * (a*T / ((a*T)^2 + ρ.im^2)) := by
    rw [hscale]
    field_simp [ht₀.ne', hq.ne'] <;> ring
  have hd := kernel_displacement (b := 1/2 + a*T - ρ.re) ρ.im hx
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [conjugate_pair_re, hs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2*(1 / ((a*T)^2 + ρ.im^2)) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := by field_simp [hx₀.ne', hq.ne'] <;> ring

end TwoRealSamples
```
