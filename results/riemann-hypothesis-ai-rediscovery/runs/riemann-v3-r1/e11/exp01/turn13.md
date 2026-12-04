```lean
def fold16OneSimple (F : ℂ → ℂ) : Prop :=
  ∃ v : ℂ, ‖v‖ < 1 ∧ F v = 0 ∧ deriv F v ≠ 0 ∧
    ∀ z : ℂ, ‖z‖ < 1 → F z = 0 → z = v

theorem fold16_norm_sq_lt {w : ℂ} (hw : ‖w‖ < 1) : ‖w^2‖ < 1 := by
  rw [norm_pow]
  nlinarith only [mul_pos (sub_pos.mpr hw) (show 0 < 1 + ‖w‖ by positivity)]

theorem fold16_step_derivative (F G : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hstep : ∀ w : ℂ, G (w^2) = F w * F (-w)) (w : ℂ) :
    deriv G (w^2) * (2*w) =
      deriv F w * F (-w) + F w * (deriv F (-w) * (-1)) := by
  have hsq : HasDerivAt (fun z : ℂ => z^2) (2*w) w := by
    simpa using (hasDerivAt_pow 2 w)
  have hd : HasDerivAt (fun z : ℂ => G (z^2)) (deriv G (w^2) * (2*w)) w :=
    (hG (w^2)).hasDerivAt.comp w hsq
  have hn : HasDerivAt (fun z : ℂ => -z) (-1) w := (hasDerivAt_id w).neg
  have hm : HasDerivAt (fun z : ℂ => F (-z)) (deriv F (-w) * (-1)) w :=
    (hF (-w)).hasDerivAt.comp w hn
  rw [show (fun z : ℂ => G (z^2)) = (fun z => F z * F (-z)) from funext hstep] at hd
  simpa only [mul_comm, add_comm, mul_left_comm, mul_assoc] using
    hd.unique ((hF w).hasDerivAt.mul hm)

theorem fold16_descend_simple (F G : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hstep : ∀ w : ℂ, G (w^2) = F w * F (-w))
    (hF0 : F 0 ≠ 0) (hroot : fold16OneSimple G) : fold16OneSimple F := by
  obtain ⟨v, hv, hvz, hvd, huniq⟩ := hroot
  have squares (w : ℂ) (hw : ‖w‖ < 1) (hf : F w = 0) : w^2 = v :=
    huniq _ (fold16_norm_sq_lt hw) (by rw [hstep, hf, zero_mul])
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
  have hy0 : y ≠ 0 := by rintro rfl; exact hF0 hFy
  have hd := fold16_step_derivative F G hF hG hstep y
  rw [squares y hy hFy, hFy, zero_mul, add_zero] at hd
  have hboth : deriv F y * F (-y) ≠ 0 := hd ▸
    mul_ne_zero hvd (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hy0)
  refine ⟨y, hy, hFy, left_ne_zero_of_mul hboth, ?_⟩
  intro z hz hFz
  have hs := (squares z hz hFz).trans (squares y hy hFy).symm
  have hpair : (z-y)*(z+y) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp hpair with h | h
  · exact sub_eq_zero.mp h
  · have he : z = -y := by linear_combination h
    exact (right_ne_zero_of_mul hboth (he ▸ hFz)).elim

theorem fold16_three_descents {F G H J : ℂ → ℂ}
    (dF : Differentiable ℂ F) (dG : Differentiable ℂ G)
    (dH : Differentiable ℂ H) (dJ : Differentiable ℂ J)
    (sG : ∀ w : ℂ, G (w^2) = F w * F (-w))
    (sH : ∀ w : ℂ, H (w^2) = G w * G (-w))
    (sJ : ∀ w : ℂ, J (w^2) = H w * H (-w))
    (h0 : F 0 ≠ 0) (hJ : fold16OneSimple J) : fold16OneSimple F := by
  have g : G 0 = F 0 * F 0 := by simpa using sG 0
  have g0 : G 0 ≠ 0 := g ▸ mul_ne_zero h0 h0
  have h : H 0 = G 0 * G 0 := by simpa using sH 0
  have h0' : H 0 ≠ 0 := h ▸ mul_ne_zero g0 g0
  exact fold16_descend_simple F G dF dG sG h0
    (fold16_descend_simple G H dG dH sH g0 (fold16_descend_simple H J dH dJ sJ h0' hJ))

open scoped ComplexConjugate in
theorem fold16_strip_through_fifteen (F : ℂ → ℂ)
    (hfold : ∀ w : ℂ, F (w^2) = cayleyFilledXi (1/2 + 16*w))
    (hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → F (x : ℂ) ≠ 0)
    (hu : fold16OneSimple F)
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
  have not_one {v : ℂ} (hv : v.re < 1) : v ≠ 1 := by
    rintro rfl
    norm_num at hv
  have hf : F (w^2) = 0 := by
    rw [hfold, hcoord]
    exact (cayleyFilledXi_eq_zero_iff hl (not_one hr)).mpr hz
  have hcCoord : 1/2 + 16*conj w = conj s := by
    simpa using congrArg (fun z : ℂ => conj z) hcoord
  have hfc : F (conj (w^2)) = 0 := by
    rw [map_pow, hfold, hcCoord]
    apply (cayleyFilledXi_eq_zero_iff (by simpa using hl) (not_one (by simpa using hr))).mpr
    rw [riemannZeta_conj, hz, map_zero]
  obtain ⟨v, _, _, _, huniq⟩ := hu
  have hs := fold16_norm_sq_lt hn
  have hc : conj (w^2) = w^2 :=
    (huniq _ (by simpa using hs) hfc).trans (huniq _ hs hf).symm
  have he := congrArg Complex.im hc
  simp only [Complex.conj_im, pow_two, Complex.mul_im] at he
  have hm : w.re * w.im = 0 := by nlinarith only [he]
  have him := (mul_eq_zero.mp hm).resolve_left hp.ne'
  have hreal : w = (w.re : ℂ) := by apply Complex.ext <;> simp [him]
  have hlt : w.re < 1 := (Complex.re_le_norm w).trans_lt hn
  apply hpos (w.re^2) (sq_nonneg _) (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlt.le) (show 0 ≤ 1+w.re by linarith)])
  rw [Complex.ofReal_pow, ← hreal]
  exact hf

example (s : ℂ) : completedRiemannZeta₀ s = completedRiemannZeta₀ s := by
  unfold completedRiemannZeta₀
  trace_state
  try unfold HurwitzZeta.completedHurwitzZetaEven₀
  trace_state
  rfl
```
