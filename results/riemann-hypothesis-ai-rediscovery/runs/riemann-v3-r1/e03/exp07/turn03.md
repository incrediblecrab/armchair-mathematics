```lean
open scoped ComplexConjugate

theorem cayley_reciprocal_tail {ρ w : ℂ} (hρ : ρ ≠ 2)
    (hw : ‖(-(1 + ρ) / (2 - ρ)) * w‖ < 1) :
    HasSum (fun k : ℕ => (-3 * w / (2 - ρ)^2) * ((-(1 + ρ) / (2 - ρ)) * w)^k)
      ((1 - w) / ((2 - ρ) + (1 + ρ) * w) - 1 / (2 - ρ)) := by
  let q : ℂ := -(1 + ρ) / (2 - ρ)
  have hz : 2 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hw' : ‖q * w‖ < 1 := hw
  have hn : 1 - q * w ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hw'
    exact lt_irrefl _ hw'
  have hq : q * (2 - ρ) = -(1 + ρ) := by
    dsimp [q]
    field_simp [hz]
  have hd : (2 - ρ) + (1 + ρ) * w = (2 - ρ) * (1 - q * w) := by
    linear_combination w * hq
  have he : -3 * w / (2 - ρ)^2 = w * (q - 1) / (2 - ρ) := by
    dsimp [q]
    field_simp [hz] <;> ring
  change HasSum (fun k : ℕ => (-3 * w / (2 - ρ)^2) * (q * w)^k) _
  have hid : (1 - w) / ((2 - ρ) + (1 + ρ) * w) - 1 / (2 - ρ) =
      (-3 * w / (2 - ρ)^2) * (1 - q * w)⁻¹ := calc
    _ = (w * (q - 1)) / ((2 - ρ) * (1 - q * w)) := by
      rw [hd]
      apply (eq_div_iff (mul_ne_zero hz hn)).mpr
      rw [sub_mul, div_mul_cancel₀ _ (mul_ne_zero hz hn), ← mul_assoc, div_mul_cancel₀ _ hz]
      ring
    _ = _ := by rw [he, ← div_eq_mul_inv, div_div]
  rw [hid]
  exact (hasSum_geometric_of_norm_lt_one hw').mul_left _

theorem cayley_factor_coeff_norm {ρ : ℂ} (hρ : ρ.re = 1 / 2) (k : ℕ) :
    ‖(-3 : ℂ) * (-(1 + ρ) / (2 - ρ))^k / (2 - ρ)^2‖ =
      2 * ((2 - ρ)⁻¹).re := by
  have hre : ((2 : ℂ) - ρ).re = 3 / 2 := by norm_num [Complex.sub_re, hρ]
  have hz : 2 - ρ ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hc : 1 + ρ = conj (2 - ρ) := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, hρ]
  have hq : ‖-(1 + ρ) / (2 - ρ)‖ = 1 := by
    rw [norm_div, norm_neg, hc, Complex.norm_conj, div_self (ne_of_gt (norm_pos_iff.mpr hz))]
  rw [norm_div, norm_mul, norm_pow, hq, one_pow, mul_one, norm_pow, Complex.inv_re, hre,
    ← Complex.sq_norm]
  norm_num <;> ring

theorem cayley_line_coeff_bound {ι : Type*} (ρ : ι → ℂ)
    (hρ : ∀ i, (ρ i).re = 1 / 2)
    (hs : Summable (fun i => ((2 - ρ i)⁻¹).re)) (k : ℕ) :
    ‖∑' i, (-3 : ℂ) * (-(1 + ρ i) / (2 - ρ i))^k / (2 - ρ i)^2‖ ≤
      2 * ∑' i, ((2 - ρ i)⁻¹).re := by
  let f : ι → ℂ := fun i => (-3 : ℂ) * (-(1 + ρ i) / (2 - ρ i))^k / (2 - ρ i)^2
  have hn (i : ι) : ‖f i‖ = 2 * ((2 - ρ i)⁻¹).re := cayley_factor_coeff_norm (hρ i) k
  have hsum : Summable (fun i => ‖f i‖) := by
    simpa only [hn] using hs.mul_left 2
  change ‖∑' i, f i‖ ≤ _
  calc
    ‖∑' i, f i‖ ≤ ∑' i, ‖f i‖ := norm_tsum_le_tsum_norm hsum
    _ = _ := by simp_rw [hn]; rw [tsum_mul_left]
```
