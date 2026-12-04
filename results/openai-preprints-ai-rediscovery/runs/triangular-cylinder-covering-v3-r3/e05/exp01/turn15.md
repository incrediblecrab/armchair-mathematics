```lean
abbrev SheetPlane := EuclideanSpace ℝ (Fin 2)

lemma sheet_gram_area {U V O : Space} {a b d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hu : inner ℝ U U = a^2) (hv : inner ℝ V V = b^2+d^2)
    (huv : inner ℝ U V = a*b)
    {S : Set (ℝ × ℝ)} {C : Set Space} (hC : MeasurableSet C)
    (hSC : ∀ p ∈ S, p.1 • U + p.2 • V + O ∈ C) :
    ENNReal.ofReal |a*d| * volume S ≤ Measure.euclideanHausdorffMeasure 2 C := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    ((a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).prod
      (d • LinearMap.snd ℝ ℝ ℝ))
  have hdet : LinearMap.det L = a*d := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, L, LinearEquiv.finTwoArrow]
  let F : ℝ × ℝ → Space := fun p => ((p.1-b*(p.2/d))/a) • U + (p.2/d) • V + O
  let p : SheetPlane → ℝ × ℝ := fun z => (z 0, z 1)
  have hp : MeasurePreserving p volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hFC : MeasurableSet (F ⁻¹' C) := by
    apply MeasurableSet.preimage hC
    dsimp [F]
    fun_prop
  have hvu : inner ℝ V U = a*b := by rwa [real_inner_comm]
  have hG : Isometry (F ∘ p) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    let r := x 0 - y 0
    let s := x 1 - y 1
    let m := (r-b*(s/d))/a
    let n := s/d
    have hsub : (F ∘ p) x - (F ∘ p) y = m • U + n • V := by
      have h₁ : m = (x 0-b*(x 1/d))/a - (y 0-b*(y 1/d))/a := by dsimp [m,r,s]; ring
      have h₂ : n = x 1/d-y 1/d := by dsimp [n,s]; ring
      rw [h₁,h₂,sub_smul,sub_smul]
      dsimp [F,p]
      abel
    have hs : ‖(F ∘ p) x - (F ∘ p) y‖^2 = ‖x-y‖^2 := by
      rw [hsub,← real_inner_self_eq_norm_sq (m • U+n • V),
        EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        hu,hv,huv,hvu,PiLp.sub_apply]
      change _ = r^2+s^2
      dsimp only [m,n]
      field_simp <;> ring
    nlinarith [norm_nonneg ((F ∘ p) x - (F ∘ p) y),norm_nonneg (x-y)]
  have himg : L '' S ⊆ F ⁻¹' C := by
    rintro z ⟨⟨x,y⟩,h,rfl⟩
    change ((a*x+b*y-b*(d*y/d))/a) • U + (d*y/d) • V + O ∈ C
    rw [show d*y/d = y by field_simp,show (a*x+b*y-b*y)/a = x by field_simp; ring]
    exact hSC (x,y) h
  calc
    ENNReal.ofReal |a*d| * volume S = volume (L '' S) := by
      simpa only [hdet] using (Measure.addHaar_image_linearMap volume L S).symm
    _ ≤ volume (F ⁻¹' C) := measure_mono himg
    _ = volume (p ⁻¹' (F ⁻¹' C)) := (hp.measure_preimage hFC.nullMeasurableSet).symm
    _ = Measure.euclideanHausdorffMeasure 2 ((F ∘ p) '' (p ⁻¹' (F ⁻¹' C))) := by
      rw [hG.euclideanHausdorffMeasure_image,EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    _ ≤ _ := measure_mono (by rintro _ ⟨z,h,rfl⟩; exact h)

lemma sheet_jac_area {U V O : Space} {J : ℝ} (hJ : 0 < J)
    (hgram : inner ℝ U U * inner ℝ V V - (inner ℝ U V)^2 = J^2)
    {S : Set (ℝ × ℝ)} {C : Set Space} (hC : MeasurableSet C)
    (hSC : ∀ p ∈ S, p.1 • U + p.2 • V + O ∈ C) :
    ENNReal.ofReal J * volume S ≤ Measure.euclideanHausdorffMeasure 2 C := by
  have hUn : U ≠ 0 := by
    rintro rfl
    simp at hgram
    nlinarith
  have ha := norm_ne_zero_iff.mpr hUn
  have he := real_inner_self_eq_norm_sq U
  have haJ : ‖U‖ * (J / ‖U‖) = J := by field_simp
  have H := sheet_gram_area (a := ‖U‖) (b := inner ℝ U V / ‖U‖) (d := J / ‖U‖)
    ha (div_ne_zero hJ.ne' ha) he (by
      field_simp
      nlinarith only [hgram,he ▸ hgram]) (by field_simp) hC hSC
  rwa [haJ,abs_of_pos hJ] at H

lemma sheet_carrier_projection (c : Cylinder) {z : Space} (hz : z ∈ c.carrier) :
    projection c.axis z ∈ c.base := by
  obtain ⟨b,hb,r,rfl⟩ := hz
  have hu : inner ℝ c.axis c.axis = 1 := by rw [real_inner_self_eq_norm_sq,c.unit_axis]; norm_num
  simpa [projection,inner_add_right,real_inner_smul_right,c.perpendicular b hb,hu] using hb
```
