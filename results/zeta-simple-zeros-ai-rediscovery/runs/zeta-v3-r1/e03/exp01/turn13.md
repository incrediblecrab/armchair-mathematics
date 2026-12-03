```lean
noncomputable def rectArgFlux (F : ℂ → ℂ) (l r b t : ℝ) : ℝ :=
  ((∫ x in l..r, (F ((x : ℂ) + (b : ℂ) * Complex.I)).im) -
   (∫ x in l..r, (F ((x : ℂ) + (t : ℂ) * Complex.I)).im)) +
  ((∫ y in b..t, (F ((r : ℂ) + (y : ℂ) * Complex.I)).re) -
   (∫ y in b..t, (F ((l : ℂ) + (y : ℂ) * Complex.I)).re))

theorem rect_regular_flux {F : ℂ → ℂ} {l r b t : ℝ}
    (hF : DifferentiableOn ℂ F (uIcc l r ×ℂ uIcc b t)) :
    rectArgFlux F l r b t = 0 := by
  let xy (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
  have hre (x y : ℝ) : (xy x y).re = x := by simp [xy]
  have him (x y : ℝ) : (xy x y).im = y := by simp [xy]
  have hor (y : ℝ) (hy : y ∈ uIcc b t) :
      IntervalIntegrable (fun x => F (xy x y)) MeasureTheory.volume l r := by
    apply ContinuousOn.intervalIntegrable
    apply hF.continuousOn.comp (g := fun x => xy x y) (by dsimp [xy]; fun_prop)
    intro x hx
    exact ⟨by simpa only [hre] using hx, by simpa only [him] using hy⟩
  have vert (x : ℝ) (hx : x ∈ uIcc l r) :
      IntervalIntegrable (fun y => F (xy x y)) MeasureTheory.volume b t := by
    apply ContinuousOn.intervalIntegrable
    apply hF.continuousOn.comp (g := fun y => xy x y) (by dsimp [xy]; fun_prop)
    intro y hy
    exact ⟨by simpa only [hre] using hx, by simpa only [him] using hy⟩
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (xy l b) (xy r t) (by simpa only [hre, him] using hF)
  simp only [hre, him, Complex.real_smul, Complex.I_mul_im] at hc ⊢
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
```
