```lean
noncomputable def rectArgFlux (F : ℂ → ℂ) (l r b t : ℝ) : ℝ :=
  ((∫ x in l..r, (F ((x : ℂ) + (b : ℂ) * I)).im) -
   (∫ x in l..r, (F ((x : ℂ) + (t : ℂ) * I)).im)) +
  ((∫ y in b..t, (F ((r : ℂ) + (y : ℂ) * I)).re) -
   (∫ y in b..t, (F ((l : ℂ) + (y : ℂ) * I)).re))

theorem rect_regular_flux {F : ℂ → ℂ} {l r b t : ℝ}
    (hF : DifferentiableOn ℂ F (uIcc l r ×ℂ uIcc b t)) :
    rectArgFlux F l r b t = 0 := by
  let xy (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
  have hre (x y : ℝ) : (xy x y).re = x := by simp [xy]
  have him (x y : ℝ) : (xy x y).im = y := by simp [xy]
  have hm (x y : ℝ) (hx : x ∈ uIcc l r) (hy : y ∈ uIcc b t) :
      xy x y ∈ uIcc l r ×ℂ uIcc b t := by
    change (xy x y).re ∈ uIcc l r ∧ (xy x y).im ∈ uIcc b t
    simpa only [hre, him] using And.intro hx hy
  have hor (y : ℝ) (hy : y ∈ uIcc b t) :
      IntervalIntegrable (fun x => F (xy x y)) MeasureTheory.volume l r := by
    apply ContinuousOn.intervalIntegrable
    change ContinuousOn (F ∘ fun x => xy x y) _
    apply hF.continuousOn.comp
    · dsimp [xy]; fun_prop
    · exact fun x hx => hm x y hx hy
  have vert (x : ℝ) (hx : x ∈ uIcc l r) :
      IntervalIntegrable (fun y => F (xy x y)) MeasureTheory.volume b t := by
    apply ContinuousOn.intervalIntegrable
    change ContinuousOn (F ∘ fun y => xy x y) _
    apply hF.continuousOn.comp
    · dsimp [xy]; fun_prop
    · exact fun y hy => hm x y hx hy
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (xy l b) (xy r t) (by simpa only [hre, him] using hF)
  simp only [hre, him] at hc
  have hi := congrArg Complex.im hc
  change (((∫ x in l..r, F (xy x b)) - ∫ x in l..r, F (xy x t)) +
    I • (∫ y in b..t, F (xy r y)) - I • (∫ y in b..t, F (xy l y))).im = 0 at hi
  simp only [sub_im, add_im, smul_eq_mul, I_mul_im] at hi
  unfold rectArgFlux
  change ((∫ x in l..r, imCLM (F (xy x b))) - (∫ x in l..r, imCLM (F (xy x t)))) +
    ((∫ y in b..t, reCLM (F (xy r y))) - (∫ y in b..t, reCLM (F (xy l y)))) = 0
  rw [imCLM.intervalIntegral_comp_comm (hor b left_mem_uIcc),
    imCLM.intervalIntegral_comp_comm (hor t right_mem_uIcc),
    reCLM.intervalIntegral_comp_comm (vert r right_mem_uIcc),
    reCLM.intervalIntegral_comp_comm (vert l left_mem_uIcc)]
  simp only [imCLM_apply, reCLM_apply]
  linarith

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
    have hd := (ha y hy).deriv.continuousAt.div (ha y hy).continuousAt hn
    exact (Complex.continuous_re.continuousAt.comp (hd.comp
      ((hw y).continuousAt.comp Complex.continuous_ofReal.continuousAt))).continuousWithinAt
```
