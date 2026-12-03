```lean
namespace DyadicRestart

theorem late_square_sum {ν H F S : ℝ} (hν : 0 < ν)
    (hheat : H ^ 2 ≤ 3 * S / ν)
    (hforce : F < Real.sqrt (2 * ν) / 16)
    (hfail : Real.sqrt (2 * ν) / 4 ≤ Real.sqrt (2 * ν) / 16 + H + F) :
    ν ^ 2 / 96 < S := by
  let d := Real.sqrt (2 * ν)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hd2 : d ^ 2 = 2 * ν := Real.sq_sqrt (by positivity)
  change F < d / 16 at hforce
  change d / 4 ≤ d / 16 + H + F at hfail
  have hh : d / 8 < H := by linarith
  have hp : 0 < H + d / 8 := by linarith
  have hsq := mul_pos (sub_pos.mpr hh) hp
  have hl : ν / 32 < H ^ 2 := by nlinarith only [hsq, hd2]
  have hu := (le_div_iff₀ hν).mp hheat
  nlinarith only [mul_lt_mul_of_pos_right hl hν, hu]

theorem bounded_mass_shell {a b : ℕ → ℝ} {ν B : ℝ}
    (hB : 0 < B) (hb : Summable b) (hBsum : (∑' j, b j) ≤ B)
    (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ 2 * b j)
    (hS : ν ^ 2 / 96 < ∑' j, (a j) ^ 2) :
    ∃ j, ν ^ 2 / (384 * B) < b j := by
  by_contra! hsmall
  let c := ν ^ 2 / (384 * B)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hle (j : ℕ) : (a j) ^ 2 ≤ (4 * c) * b j := calc
    (a j) ^ 2 = a j * a j := pow_two _
    _ ≤ (2 * c) * a j := by
      apply mul_le_mul_of_nonneg_right _ (ha j)
      exact (hab j).trans (mul_le_mul_of_nonneg_left (hsmall j) (by norm_num))
    _ ≤ (2 * c) * (2 * b j) := mul_le_mul_of_nonneg_left (hab j) (by positivity)
    _ = _ := by ring
  have hg : Summable (fun j => (4 * c) * b j) := hb.mul_left _
  have hs : Summable (fun j => (a j) ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg (a j)) hle hg
  have hu : (∑' j, (4 * c) * b j) ≤ ν ^ 2 / 96 := by
    rw [tsum_mul_left]
    calc
      (4 * c) * (∑' j, b j) ≤ (4 * c) * B :=
        mul_le_mul_of_nonneg_left hBsum (by positivity)
      _ = _ := by dsimp [c]; field_simp [hB.ne']; <;> ring
  exact (not_lt_of_ge ((hs.tsum_le_tsum hle hg).trans hu)) hS

end DyadicRestart

#check MeasureTheory.eLpNorm_mono_ae
#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check intervalIntegral.integral_finset_sum
#check intervalIntegral.integral_mono_on
#check MeasureTheory.lintegral_iSup
#check MeasureTheory.ofReal_integral_eq_lintegral_ofReal
```
