```lean
noncomputable def sheetVec (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

lemma sheet_inner_coords (v w : Space) :
    inner ℝ v w = v 0*w 0 + v 1*w 1 + v 2*w 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  <;> ring

lemma sheet_inner_projected {u : Space} (hu : ‖u‖ = 1) (v w : Space) :
    inner ℝ (projection u v) (projection u w) =
      inner ℝ v w - inner ℝ u v * inner ℝ u w := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  rw [projection,projection]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,huu]
  rw [real_inner_comm v u]
  ring

lemma sheet_projected_gram {u : Space} (hu : ‖u‖ = 1) (v w : Space) :
    inner ℝ (projection u v) (projection u v) * inner ℝ (projection u w) (projection u w) -
        (inner ℝ (projection u v) (projection u w))^2 =
    (u 0*(v 1*w 2-v 2*w 1) + u 1*(v 2*w 0-v 0*w 2) +
      u 2*(v 0*w 1-v 1*w 0))^2 := by
  have hn := real_inner_self_eq_norm_sq u
  rw [hu,sheet_inner_coords] at hn
  simp only [sheet_inner_projected hu,sheet_inner_coords]
  linear_combination
    -((v 0*v 0+v 1*v 1+v 2*v 2)*(w 0*w 0+w 1*w 1+w 2*w 2)-
      (v 0*w 0+v 1*w 1+v 2*w 2)^2)*hn

lemma sheet_sign_square (a b c : ℝ) :
    ∃ e f : ℝ, |e| = 1 ∧ |f| = 1 ∧ a^2+b^2+c^2 ≤ (e*f*a+f*b-e*c)^2 := by
  by_contra! h
  have h₁ := h 1 1 (by norm_num) (by norm_num)
  have h₂ := h 1 (-1) (by norm_num) (by norm_num)
  have h₃ := h (-1) 1 (by norm_num) (by norm_num)
  have h₄ := h (-1) (-1) (by norm_num) (by norm_num)
  nlinarith only [h₁,h₂,h₃,h₄]

noncomputable def sheetU (e f : ℝ) := sheetVec 0 (e*Real.sqrt 2) (f*Real.sqrt 2)
noncomputable def sheetV (e f : ℝ) := sheetVec 1 (-e*Real.sqrt 2/2) (f*Real.sqrt 2/2)

lemma sheet_jac_formula {u : Space} (hu : ‖u‖ = 1) (e f : ℝ) :
    let U := projection u (sheetU e f)
    let V := projection u (sheetV e f)
    inner ℝ U U * inner ℝ V V - (inner ℝ U V)^2 =
      (e*f*(2*u 0)+f*(Real.sqrt 2*u 1)-e*(Real.sqrt 2*u 2))^2 := by
  dsimp only
  rw [sheet_projected_gram hu]
  congr 1
  change u 0*(e*Real.sqrt 2*(f*Real.sqrt 2/2)-f*Real.sqrt 2*(-e*Real.sqrt 2/2))+
    u 1*(f*Real.sqrt 2*1-0*(f*Real.sqrt 2/2))+
    u 2*(0*(-e*Real.sqrt 2/2)-e*Real.sqrt 2*1) = _
  linear_combination (u 0*e*f) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

lemma sheet_good_direction {u : Space} (hu : ‖u‖ = 1) :
    ∃ e f : ℝ, |e| = 1 ∧ |f| = 1 ∧
      2 ≤ (e*f*(2*u 0)+f*(Real.sqrt 2*u 1)-e*(Real.sqrt 2*u 2))^2 := by
  obtain ⟨e,f,he,hf,H⟩ := sheet_sign_square (2*u 0) (Real.sqrt 2*u 1) (Real.sqrt 2*u 2)
  refine ⟨e,f,he,hf,le_trans ?_ H⟩
  have hn := real_inner_self_eq_norm_sq u
  rw [hu,sheet_inner_coords] at hn
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith only [hn,sq_nonneg (u 0)]
```
