```lean
open MeasureTheory Set Filter
open scoped Topology

#find riemannZeta _ = _
#find _ = riemannZeta _
#find Tendsto _ atTop (𝓝 (riemannZeta _))
#find HasSum _ (riemannZeta _)

theorem pick_band_minorant_of_zeta_bound {t : ℝ} (ht : 14 ≤ |t|)
    (hζ : ‖riemannZeta (⟨1 / 2, t⟩ : ℂ)‖ < 5) :
    ‖pickZetaB (⟨1 / 2, t⟩ : ℂ)‖ < 1 / 8 := by
  let s : ℂ := ⟨1 / 2, t⟩
  have hre : s.re = 1 / 2 := rfl
  have h1 : s ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hre
    norm_num at hre
  have hn : 14 ≤ ‖s‖ := ht.trans (Complex.abs_im_le_norm s)
  have he : ‖s - 1‖ = ‖s‖ := by
    have hh : ‖s - 1‖ ^ 2 = ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, sub_zero, hre]
      ring
    nlinarith only [hh, norm_nonneg (s - 1), norm_nonneg s]
  change ‖riemannZeta s‖ < 5 at hζ
  change ‖pickZetaB s‖ < 1 / 8
  rw [pickZetaB, if_neg h1, norm_div, norm_mul, norm_mul, norm_pow, he,
    show ‖(4 : ℂ)‖ = 4 by norm_num, div_lt_iff₀ (by positivity : 0 < 4 * ‖s‖ ^ 2)]
  nlinarith only [mul_pos (by linarith only [hn] : 0 < ‖s‖)
    (by linarith only [hn, hζ] : 0 < ‖s‖ / 2 - ‖riemannZeta s‖)]
```
