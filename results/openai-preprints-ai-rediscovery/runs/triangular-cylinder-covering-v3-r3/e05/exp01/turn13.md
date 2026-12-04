```lean
abbrev SheetPlane := EuclideanSpace ℝ (Fin 2)

noncomputable def sheetOrtho (u v : Space) (p : ℝ × ℝ) : Space :=
  p.1 • u + p.2 • v

lemma sheet_ortho_area {u v : Space}
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Measure.euclideanHausdorffMeasure 2 (sheetOrtho u v '' S) = volume S := by
  let p : SheetPlane → ℝ × ℝ := fun z => (z 0, z 1)
  have hp : MeasurePreserving p volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hs : Function.Surjective p := by
    rintro ⟨x,y⟩
    exact ⟨WithLp.toLp 2 ![x,y], rfl⟩
  let G := fun z : SheetPlane => sheetOrtho u v (p z)
  have hG : Isometry G := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    have hsub : G x - G y = (x 0-y 0) • u + (x 1-y 1) • v := by
      dsimp [G,p,sheetOrtho]
      rw [sub_smul,sub_smul]
      abel
    have hvu : inner ℝ v u = 0 := by rwa [real_inner_comm]
    have hsq : ‖G x-G y‖^2 = ‖x-y‖^2 := by
      rw [hsub,← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
      simp [inner_add_left,inner_add_right,real_inner_smul_left,
        real_inner_smul_right,hu,hv,huv,hvu,Fin.sum_univ_two,PiLp.sub_apply]
      <;> ring
    nlinarith [norm_nonneg (G x - G y), norm_nonneg (x-y)]
  have heq : sheetOrtho u v '' S = G '' (p ⁻¹' S) := by
    ext z
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨y,rfl⟩ := hs b
      exact ⟨y,hb,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨p y,hy,rfl⟩
  rw [heq,hG.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact hp.measure_preimage hS.nullMeasurableSet

#check EuclideanSpace.euclideanHausdorffMeasure_eq_volume
#check WithLp.homeomorph
#check OrthonormalBasis.prod
#check OrthonormalBasis.sum_repr
#check OrthonormalBasis.repr_self
#check Submodule.finrank_orthogonal_span_singleton
#check Submodule.finrank_add_finrank_orthogonal
#check finrank_span_singleton
#check stdOrthonormalBasis
#check Matrix.crossProduct
#check crossProduct
#check EuclideanSpace.inner_eq_star_dotProduct
#check Real.sqrt_div
```
