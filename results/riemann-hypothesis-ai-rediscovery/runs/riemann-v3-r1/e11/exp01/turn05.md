```lean
def fold16OneSimple (F : ℂ → ℂ) : Prop :=
  ∃ v : ℂ, ‖v‖ < 1 ∧ F v = 0 ∧ deriv F v ≠ 0 ∧
    ∀ z : ℂ, ‖z‖ < 1 → F z = 0 → z = v

theorem fold16_norm_sq_lt {w : ℂ} (hw : ‖w‖ < 1) : ‖w^2‖ < 1 := by
  rw [norm_pow]
  nlinarith only [mul_pos (sub_pos.mpr hw) (show 0 < 1 + ‖w‖ by positivity)]

theorem fold16_descend_simple (F G : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hstep : ∀ w : ℂ, G (w^2) = F w * F (-w))
    (hF0 : F 0 ≠ 0) (hroot : fold16OneSimple G) : fold16OneSimple F := by
  obtain ⟨v, hv, hvz, hvd, huniq⟩ := hroot
  have squares (w : ℂ) (hw : ‖w‖ < 1) (hf : F w = 0) : w^2 = v :=
    huniq _ (fold16_norm_sq_lt hw) (by rw [hstep, hf, zero_mul])
  have regular (w : ℂ) (hw : ‖w‖ < 1) (hf : F w = 0) :
      F (-w) ≠ 0 ∧ deriv F w ≠ 0 := by
    have hw0 : w ≠ 0 := by rintro rfl; exact hF0 hf
    have hd : HasDerivAt (fun z : ℂ => G (z^2)) (deriv G (w^2) * (2*w)) w := by
      simpa [Function.comp_def] using
        ((hG (w^2)).hasDerivAt.comp w ((hasDerivAt_id w).pow 2))
    have hn : HasDerivAt (fun z : ℂ => F (-z)) (deriv F (-w) * (-1)) w :=
      (hF (-w)).hasDerivAt.comp w (hasDerivAt_id w).neg
    rw [show (fun z : ℂ => G (z^2)) = (fun z => F z * F (-z)) from funext hstep] at hd
    have he := hd.unique ((hF w).hasDerivAt.mul hn)
    have hne : deriv G (w^2) * (2*w) ≠ 0 :=
      mul_ne_zero (by rwa [squares w hw hf]) (mul_ne_zero (by norm_num) hw0)
    constructor <;> intro h <;> exact hne (by simpa [hf, h] using he)
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x^2 = v := by
    by_cases h : v = 0
    · exact ⟨0, by simp [h]⟩
    · refine ⟨Complex.exp (Complex.log v / 2), ?_⟩
      rw [pow_two, ← Complex.exp_add,
        show Complex.log v / 2 + Complex.log v / 2 = Complex.log v by ring,
        Complex.exp_log h]
  have hxlt : ‖x‖ < 1 := by
    rw [← hx, norm_pow] at hv
    by_contra! h
    nlinarith only [hv, h, sq_nonneg (‖x‖ - 1)]
  have hp : F x * F (-x) = 0 := by rw [← hstep, hx, hvz]
  obtain ⟨y, hy, hFy⟩ : ∃ y : ℂ, ‖y‖ < 1 ∧ F y = 0 := by
    rcases mul_eq_zero.mp hp with h | h
    · exact ⟨x, hxlt, h⟩
    · exact ⟨-x, by simpa using hxlt, h⟩
  obtain ⟨hopp, hder⟩ := regular y hy hFy
  refine ⟨y, hy, hFy, hder, ?_⟩
  intro z hz hFz
  have hs := (squares z hz hFz).trans (squares y hy hFy).symm
  have hpair : (z-y)*(z+y) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp hpair with h | h
  · exact sub_eq_zero.mp h
  · have he : z = -y := by linear_combination h
    exact (hopp (he ▸ hFz)).elim

theorem fold16_strip_through_fifteen (F : ℂ → ℂ)
    (hfold : ∀ w : ℂ, F (w^2) = cayleyFilledXi (1/2 + 16*w))
    (hconj : ∀ z : ℂ, F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z))
    (hpos : ∀ x : ℝ, 0 ≤ x → F (x : ℂ) ≠ 0) (hu : fold16OneSimple F)
    {s : ℂ} (hl : 1/2 < s.re) (hr : s.re < 1) (ht : |s.im| ≤ 15) :
    riemannZeta s ≠ 0 := by
  intro hz
  let w : ℂ := ⟨(s.re-1/2)/16, s.im/16⟩
  have hcoord : 1/2 + 16*w = s := by
    apply Complex.ext <;>
      norm_num [w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring
  have hp : 0 < w.re := by change 0 < (s.re-1/2)/16; linarith
  have hn : ‖w‖ < 1 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    rw [abs_of_pos hp]
    have hi : |w.im| ≤ 15/16 := by
      change |s.im/16| ≤ 15/16
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      linarith
    have htop : w.re < 1/32 := by change (s.re-1/2)/16 < 1/32; linarith
    linarith
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hr
  have hf : F (w^2) = 0 := by
    rw [hfold, hcoord]
    exact (cayleyFilledXi_eq_zero_iff hl h1).mpr hz
  obtain ⟨v, _, _, _, huniq⟩ := hu
  have hs := fold16_norm_sq_lt hn
  have hc : (starRingEnd ℂ) (w^2) = w^2 :=
    (huniq _ (by simpa using hs) (by rw [hconj, hf, map_zero])).trans
      (huniq _ hs hf).symm
  have he := congrArg Complex.im hc
  simp only [Complex.conj_im, pow_two, Complex.mul_im] at he
  have hm : w.re * w.im = 0 := by nlinarith only [he]
  have him := (mul_eq_zero.mp hm).resolve_left hp.ne'
  have hreal : w = (w.re : ℂ) := by apply Complex.ext <;> simp [him]
  apply hpos (w.re^2) (sq_nonneg _)
  rw [Complex.ofReal_pow, ← hreal]
  exact hf
```
