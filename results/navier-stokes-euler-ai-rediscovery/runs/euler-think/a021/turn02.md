```lean
private theorem det_three_deriv_zero_of_trace_zero
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {G : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) ((G * A t) i j) t)
    (hG : G.trace = 0) :
    HasDerivAt (fun s => (A s).det) 0 t := by
  have htr : G 0 0 + G 1 1 + G 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hG
  have h22 : G 2 2 = -(G 0 0 + G 1 1) := by linarith only [htr]
  have term (i j k : Fin 3) := ((hA 0 i).mul (hA 1 j)).mul (hA 2 k)
  have d := (((((term 0 1 2).add (term 1 2 0)).add (term 2 0 1)).sub
    (term 0 2 1)).sub (term 1 0 2)).sub (term 2 1 0)
  convert d using 1 <;> first
    | rfl
    | (funext q; simp only [Matrix.det_fin_three, Pi.add_apply, Pi.sub_apply,
        Pi.mul_apply] <;> ring)
    | (simp only [Matrix.mul_apply, Fin.sum_univ_three, Pi.mul_apply, Pi.add_apply,
        Pi.sub_apply, h22] <;> ring)

/-- Volume domination on surviving labels follows from the spatial variational
equation and injectivity. No uniform bound on the velocity gradient, or
surjectivity or differentiability of the chart on dead labels, is required. -/
theorem EulerGlobalSol.backward_chart_compression
    {u₀ : HalvingAction.X → HalvingAction.X}
    {v : HalvingAction.X → ℝ → HalvingAction.X}
    {p : HalvingAction.X → ℝ → ℝ} (hs : EulerGlobalSol u₀ v p)
    (Y : HalvingAction.X → ℝ → HalvingAction.X) (b : HalvingAction.X → ℝ)
    (D : HalvingAction.X → ℝ → HalvingAction.X →L[ℝ] HalvingAction.X) (T : ℝ)
    (mY : Measurable (Function.uncurry Y)) (mb : Measurable b)
    (inj : ∀ t ∈ Ioc 0 T, InjOn (Y · t) {a | b a < t})
    (space : ∀ t ∈ Ioc 0 T, ∀ a, b a < t →
      HasFDerivWithinAt (Y · t) (D a t) {y | b y < t} a)
    (terminal : ∀ a, b a < T → D a T = ContinuousLinearMap.id ℝ HalvingAction.X)
    (variation : ∀ a q, b a < q → q ≤ T → ∀ w : HalvingAction.X,
      HasDerivAt (fun s => D a s w)
        (fderiv ℝ (v · q) (Y a q) (D a q w)) q) :
    ∀ t ∈ Ioc 0 T,
      Measure.map (Y · t) (volume.restrict {a | b a < t}) ≤ volume := by
  classical
  intro t ht
  let S : Set HalvingAction.X := {a | b a < t}
  let F : HalvingAction.X → HalvingAction.X := (Y · t)
  have mS : MeasurableSet S := measurableSet_lt mb measurable_const
  have mF : Measurable F := mY.comp (measurable_id.prodMk measurable_const)
  have jac (a : HalvingAction.X) (ha : a ∈ S) : (D a t).toLinearMap.det = 1 := by
    change b a < t at ha
    let B := (EuclideanSpace.basisFun (ι := Fin 3) (𝕜 := ℝ)).toBasis
    let A := fun s : ℝ => LinearMap.toMatrix B B (D a s).toLinearMap
    let L := fun s : ℝ => fderiv ℝ (v · s) (Y a s)
    let G := fun s : ℝ => LinearMap.toMatrix B B (L s).toLinearMap
    have ddet (q : ℝ) (hq : q ∈ Icc t T) :
        HasDerivAt (fun s => (A s).det) 0 q := by
      apply det_three_deriv_zero_of_trace_zero (G := G q)
      · intro i j
        let l : HalvingAction.X →L[ℝ] ℝ :=
          ⟨B.coord i, (B.coord i).continuous_of_finiteDimensional⟩
        have hd := l.hasFDerivAt.comp_hasDerivAt q
          (variation a q (ha.trans_le hq.1) hq.2 (B j))
        have hm : LinearMap.toMatrix B B ((L q).toLinearMap.comp (D a q).toLinearMap) =
            G q * A q := by
          dsimp only [G, A]
          apply LinearMap.toMatrix_comp
        rw [← hm]
        first
        | exact hd
        | simpa [A, l, L, LinearMap.toMatrix_apply, Function.comp_def] using hd
      · calc
          (G q).trace = LinearMap.trace ℝ HalvingAction.X (L q).toLinearMap := by
            dsimp only [G]
            first
            | symm; apply LinearMap.trace_eq_matrix_trace
            | apply LinearMap.trace_toMatrix
            | exact?
          _ = 0 := hs.incompressible (Y a q) q (ht.1.le.trans hq.1)
    have he : (A t).det = (A T).det := by
      rcases ht.2.eq_or_lt with he | hlt
      · exact congrArg (fun s => (A s).det) he
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s => (A s).det)
        (fun _ : ℝ => (0 : ℝ)) hlt
        (fun q hq => (ddet q hq).continuousAt.continuousWithinAt)
        (fun q hq => ddet q ⟨hq.1.le, hq.2.le⟩)
      have hz := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hc
      linarith only [hz]
    have hdet (q : ℝ) : (A q).det = (D a q).toLinearMap.det := by
      dsimp only [A]
      first | apply LinearMap.det_toMatrix | simp
    rw [hdet t, hdet T, terminal a (ha.trans_le ht.2)] at he
    simpa using he
  have image_volume (U : Set HalvingAction.X) (hU : MeasurableSet U) (hUS : U ⊆ S) :
      volume (F '' U) = volume U := by
    have hd : ∀ x ∈ U, HasFDerivWithinAt F (D x t) U x :=
      fun x hx => (space t ht x (hUS hx)).mono hUS
    have hi : InjOn F U := (inj t ht).mono hUS
    calc
      volume (F '' U) = ∫⁻ x in U, ENNReal.ofReal |(D x t).toLinearMap.det| := by
        first
        | exact addHaar_image_eq_lintegral_abs_det_fderiv volume hU hd hi
        | exact addHaar_image_eq_lintegral_abs_det_fderiv hU hd hi
        | simpa using lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hd hi
            (fun _ => (1 : ENNReal))
        | exact?
      _ = ∫⁻ _x in U, (1 : ENNReal) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) hU] with x hx
        simp [jac x (hUS hx)]
      _ = volume U := by simp
  change Measure.map F (volume.restrict S) ≤ volume
  refine Measure.le_iff.mpr ?_
  intro U hU
  rw [Measure.map_apply mF hU, Measure.restrict_apply (mF hU)]
  calc
    volume (F ⁻¹' U ∩ S) = volume (F '' (F ⁻¹' U ∩ S)) :=
      (image_volume _ ((mF hU).inter mS) (fun _ hx => hx.2)).symm
    _ ≤ volume U := by
      apply measure_mono
      rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
      exact hx
```
