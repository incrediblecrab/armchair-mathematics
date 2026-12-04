```lean
private abbrev FacePlane := EuclideanSpace ℝ (Fin 2)

def faceMixedProduct (u a b : Space) : ℝ :=
  u 0 * (a 1 * b 2 - a 2 * b 1) +
  u 1 * (a 2 * b 0 - a 0 * b 2) +
  u 2 * (a 0 * b 1 - a 1 * b 0)

private theorem face_inner_two (a b : FacePlane) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply, mul_comm]

private theorem face_inner_three (a b : Space) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply, mul_comm, add_assoc]

private theorem face_projected_inner (u : Space) (hu : ‖u‖ = 1) (a b : Space) :
    inner ℝ (projection u a) (projection u b) =
      inner ℝ a b - inner ℝ u a * inner ℝ u b := by
  simp only [projection, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
    real_inner_comm a u]
  ring

private theorem face_mixed_gram (u a b : Space) (hu : ‖u‖ = 1) :
    (inner ℝ a a - (inner ℝ u a)^2) * (inner ℝ b b - (inner ℝ u b)^2) -
      (inner ℝ a b - inner ℝ u a * inner ℝ u b)^2 =
        (faceMixedProduct u a b)^2 := by
  have key :
      (inner ℝ a a - (inner ℝ u a)^2) * (inner ℝ b b - (inner ℝ u b)^2) -
        (inner ℝ a b - inner ℝ u a * inner ℝ u b)^2 - (faceMixedProduct u a b)^2 =
      (1 - inner ℝ u u) * (inner ℝ a a * inner ℝ b b - (inner ℝ a b)^2) := by
    simp only [face_inner_three, faceMixedProduct]
    ring
  have hunit : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  rw [hunit, sub_self, zero_mul] at key
  exact sub_eq_zero.mp key

/-- Exact projected area for a planar mask, with the Jacobian computed from the
three input vectors. This also covers edge-on masks and overlapping cell unions. -/
theorem projectedFace_mixedMask_price
    (u p : Space) (hu : ‖u‖ = 1)
    (F : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Space)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    shadowArea ((fun x => p + F x) '' s) u =
      |faceMixedProduct u (F (EuclideanSpace.basisFun ℝ (Fin 2) 0))
        (F (EuclideanSpace.basisFun ℝ (Fin 2) 1))| * (volume s).toReal := by
  classical
  let V : Submodule ℝ Space := (ℝ ∙ u)ᗮ
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hdV : Module.finrank ℝ V = 2 := by
    have hs : Module.finrank ℝ (ℝ ∙ u) = 1 := by
      first | exact finrank_span_singleton hu0 | exact?
    have H : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ V =
        Module.finrank ℝ Space := by
      first | exact Submodule.finrank_add_finrank_orthogonal _ | exact?
    have hd : Module.finrank ℝ Space = 3 := by simp [Space]
    omega
  let B : OrthonormalBasis (Fin 2) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hdV)
  let πu : Space →ₗ[ℝ] Space :=
    { toFun := projection u
      map_add' := fun x y => by
        simp only [projection, inner_add_right, add_smul]
        abel
      map_smul' := fun c x => by
        simp [projection, real_inner_smul_right, smul_sub, smul_smul] }
  have hper (x : Space) : πu x ∈ V := by
    intro y hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change inner ℝ (r • u) (x - (inner ℝ u x) • u) = 0
    simp [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
  let A : FacePlane →ₗ[ℝ] V :=
    (πu.comp F).codRestrict V (fun t => hper (F t))
  let L : FacePlane →ₗ[ℝ] FacePlane :=
    B.repr.toLinearEquiv.toLinearMap.comp A
  let j (y : FacePlane) := πu p + ((B.repr.symm y : V) : Space)
  have hj : Isometry j := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    calc
      dist (j x) (j y) = dist (B.repr.symm x) (B.repr.symm y) := by
        change dist (πu p + ((B.repr.symm x : V) : Space))
          (πu p + ((B.repr.symm y : V) : Space)) =
          dist ((B.repr.symm x : V) : Space) ((B.repr.symm y : V) : Space)
        simp
      _ = _ := B.repr.symm.isometry.dist_eq x y
  have himg : projection u '' ((fun t => p + F t) '' s) = j '' (L '' s) := by
    simp only [Set.image_image]
    apply Set.image_congr
    intro x _
    change πu (p + F x) = πu p + ((B.repr.symm (B.repr (A x)) : V) : Space)
    rw [map_add, B.repr.symm_apply_apply]
    rfl
  have hprice : shadowArea ((fun t => p + F t) '' s) u =
      |LinearMap.det L| * (volume s).toReal := by
    have hvol : (volume : Measure FacePlane) (L '' s) =
        ENNReal.ofReal |LinearMap.det L| * volume s :=
      Measure.addHaar_image_linearMap _ _ _
    unfold shadowArea area
    rw [himg, hj.euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hvol,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  let e := EuclideanSpace.basisFun ℝ (Fin 2)
  let a := L (e 0)
  let b := L (e 1)
  have hd : LinearMap.det L = a 0 * b 1 - b 0 * a 1 := by
    calc
      _ = (LinearMap.toMatrix e.toBasis e.toBasis L).det :=
        (LinearMap.det_toMatrix _ _).symm
      _ = _ := by
        rw [Matrix.det_fin_two]
        first | rfl | simp [LinearMap.toMatrix_apply, e, a, b, mul_comm]
  have hip (x y : FacePlane) : inner ℝ (L x) (L y) =
      inner ℝ (projection u (F x)) (projection u (F y)) := by
    change inner ℝ (B.repr (A x)) (B.repr (A y)) = inner ℝ (A x) (A y)
    exact B.repr.inner_map_map _ _
  have hsquare : (LinearMap.det L)^2 =
      (faceMixedProduct u (F (e 0)) (F (e 1)))^2 := by
    calc
      _ = inner ℝ a a * inner ℝ b b - (inner ℝ a b)^2 := by
        rw [hd]
        simp only [face_inner_two]
        ring
      _ = _ := by
        dsimp only [a, b]
        simp only [hip, face_projected_inner u hu]
        simpa only [pow_two] using face_mixed_gram u (F (e 0)) (F (e 1)) hu
  have habs := congrArg Real.sqrt hsquare
  simp only [Real.sqrt_sq_eq_abs] at habs
  exact hprice.trans (congrArg (fun r : ℝ => r * (volume s).toReal) habs)
```
