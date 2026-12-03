```lean
noncomputable def rectArgFlux (F : ℂ → ℂ) (l r b t : ℝ) : ℝ :=
  ((∫ x in l..r, (F ((x : ℂ) + (b : ℂ) * I)).im) -
   (∫ x in l..r, (F ((x : ℂ) + (t : ℂ) * I)).im)) +
  ((∫ y in b..t, (F ((r : ℂ) + (y : ℂ) * I)).re) -
   (∫ y in b..t, (F ((l : ℂ) + (y : ℂ) * I)).re))

def RectEdgeContinuous (F : ℂ → ℂ) (l r b t : ℝ) : Prop :=
  (∀ y, y = b ∨ y = t → ContinuousOn
    (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) (uIcc l r)) ∧
  (∀ x, x = l ∨ x = r → ContinuousOn
    (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * I)) (uIcc b t))

theorem rectArgFlux_add {F H : ℂ → ℂ} {l r b t : ℝ}
    (hF : RectEdgeContinuous F l r b t) (hH : RectEdgeContinuous H l r b t) :
    rectArgFlux (F + H) l r b t = rectArgFlux F l r b t + rectArgFlux H l r b t := by
  have hh (y : ℝ) (hy : y = b ∨ y = t) :
      (∫ x in l..r, ((F + H) ((x : ℂ) + (y : ℂ) * I)).im) =
      (∫ x in l..r, (F ((x : ℂ) + (y : ℂ) * I)).im) +
      (∫ x in l..r, (H ((x : ℂ) + (y : ℂ) * I)).im) :=
    intervalIntegral.integral_add
      ((continuous_im.comp_continuousOn (hF.1 y hy)).intervalIntegrable _ _)
      ((continuous_im.comp_continuousOn (hH.1 y hy)).intervalIntegrable _ _)
  have hv (x : ℝ) (hx : x = l ∨ x = r) :
      (∫ y in b..t, ((F + H) ((x : ℂ) + (y : ℂ) * I)).re) =
      (∫ y in b..t, (F ((x : ℂ) + (y : ℂ) * I)).re) +
      (∫ y in b..t, (H ((x : ℂ) + (y : ℂ) * I)).re) :=
    intervalIntegral.integral_add
      ((continuous_re.comp_continuousOn (hF.2 x hx)).intervalIntegrable _ _)
      ((continuous_re.comp_continuousOn (hH.2 x hx)).intervalIntegrable _ _)
  unfold rectArgFlux
  rw [hh b (.inl rfl), hh t (.inr rfl), hv r (.inr rfl), hv l (.inl rfl)]
  ring

theorem rectPole_cont {l r b t : ℝ} {p : ℂ}
    (hl : l < p.re) (hr : p.re < r) (hb : b < p.im) (ht : p.im < t) :
    RectEdgeContinuous (fun z => (z - p)⁻¹) l r b t := by
  have hx (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have hy (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  constructor
  · intro y he
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x _
    apply sub_ne_zero.mpr
    intro h
    have H := congrArg Complex.im h
    rw [hy] at H
    rcases he with rfl | rfl <;> linarith
  · intro x he
    apply ContinuousOn.inv₀ (by fun_prop)
    intro y _
    apply sub_ne_zero.mpr
    intro h
    have H := congrArg Complex.re h
    rw [hx] at H
    rcases he with rfl | rfl <;> linarith

theorem vertical_log_flux {Q : ℂ → ℂ} {x b t : ℝ}
    (ha : ∀ y ∈ uIcc b t, AnalyticAt ℂ Q ((x : ℂ) + (y : ℂ) * I))
    (hs : ∀ y ∈ uIcc b t, Q ((x : ℂ) + (y : ℂ) * I) ∈ slitPlane) :
    (∫ y in b..t, (logDeriv Q ((x : ℂ) + (y : ℂ) * I)).re) =
      (Q ((x : ℂ) + (t : ℂ) * I)).arg - (Q ((x : ℂ) + (b : ℂ) * I)).arg := by
  let w (z : ℂ) := (x : ℂ) + z * I
  have hw (z : ℂ) : HasDerivAt w I z := by
    simpa [w] using (((hasDerivAt_id z).mul_const I).const_add (x : ℂ))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y hy
    have H := ((((Complex.hasDerivAt_log (hs y hy)).comp _ (ha y hy).differentiableAt.hasDerivAt).comp
      (y : ℂ) (hw y)).const_mul (-I)).real_of_complex
    simpa [Function.comp_def, w, Complex.log_im, logDeriv, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using H
  · apply ContinuousOn.intervalIntegrable
    intro y hy
    have hn : Q (w y) ≠ 0 := by
      intro hz
      have hh := Complex.mem_slitPlane_iff.mp (hs y hy)
      change 0 < (Q (w y)).re ∨ (Q (w y)).im ≠ 0 at hh
      simp [hz] at hh
    have hd : ContinuousAt (fun z => deriv Q z / Q z) (w y) :=
      (ha y hy).deriv.continuousAt.div (ha y hy).continuousAt hn
    have hw' : ContinuousAt (fun v : ℝ => w (v : ℂ)) y :=
      (hw y).continuousAt.comp Complex.continuous_ofReal.continuousAt
    have hcomp : ContinuousAt (fun v : ℝ => deriv Q (w v) / Q (w v)) y := hd.comp hw'
    exact (Complex.continuous_re.continuousAt.comp hcomp).continuousWithinAt
```
