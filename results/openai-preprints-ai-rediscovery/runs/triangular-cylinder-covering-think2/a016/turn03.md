```lean
private abbrev FacePlane := EuclideanSpace ℝ (Fin 2)

def faceMixedProduct (u a b : Space) : ℝ :=
  u 0 * (a 1 * b 2 - a 2 * b 1) +
  u 1 * (a 2 * b 0 - a 0 * b 2) +
  u 2 * (a 0 * b 1 - a 1 * b 0)

private theorem face_inner_two (a b : FacePlane) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]

private theorem face_inner_three (a b : Space) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm, add_assoc]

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

private theorem face_det_two (L : FacePlane →ₗ[ℝ] FacePlane) :
    LinearMap.det L =
      (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 *
        (L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 -
      (L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 *
        (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  calc
    _ = (LinearMap.toMatrix e.toBasis e.toBasis L).det :=
      (LinearMap.det_toMatrix _ _).symm
    _ = _ := by
      rw [Matrix.det_fin_two]
      first | rfl | simp [LinearMap.toMatrix_apply, e, mul_comm]

set_option maxHeartbeats 800000 in
theorem projectedFace_mixedMask_price
    (u p : Space) (hu : ‖u‖ = 1)
    (F : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Space)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    shadowArea ((fun x => p + F x) '' s) u =
      |faceMixedProduct u (F (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (F (EuclideanSpace.basisFun (Fin 2) ℝ 1))| * (volume s).toReal := by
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
      real_inner_self_eq_norm_sq, hu] <;> ring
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
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hip (x y : FacePlane) : inner ℝ (L x) (L y) =
      inner ℝ (projection u (F x)) (projection u (F y)) := by
    change inner ℝ (B.repr (A x)) (B.repr (A y)) = inner ℝ (A x) (A y)
    exact B.repr.inner_map_map _ _
  have hsquare : (LinearMap.det L)^2 =
      (faceMixedProduct u (F (e 0)) (F (e 1)))^2 := by
    calc
      _ = inner ℝ (L (e 0)) (L (e 0)) * inner ℝ (L (e 1)) (L (e 1)) -
          (inner ℝ (L (e 0)) (L (e 1)))^2 := by
        rw [face_det_two]
        simp only [face_inner_two]
        dsimp only [e]
        ring
      _ = _ := by
        simp only [hip, face_projected_inner u hu]
        simpa only [pow_two] using face_mixed_gram u (F (e 0)) (F (e 1)) hu
  have habs := congrArg Real.sqrt hsquare
  simp only [Real.sqrt_sq_eq_abs] at habs
  exact hprice.trans (congrArg (fun r : ℝ => r * (volume s).toReal) habs)

private def faceSquare : Set FacePlane :=
  {z | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1}

private theorem faceSquare_volume : volume faceSquare = 1 := by
  let C : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Icc (0 : ℝ) 1
  have hm : MeasurePreserving (fun x : FacePlane => WithLp.ofLp x) volume volume := by
    first
    | exact EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
    | exact (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm
    | change MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume
      exact?
    | exact?
  have hC : MeasurableSet C := by
    first
    | exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
    | dsimp [C]; measurability
  have he : faceSquare = (fun x : FacePlane => WithLp.ofLp x) ⁻¹' C := by
    ext x
    change (_ ∧ _) ↔ ∀ i ∈ (Set.univ : Set (Fin 2)), x i ∈ Icc (0 : ℝ) 1
    constructor
    · rintro ⟨h₀,h₁⟩ i _
      fin_cases i <;> assumption
    · intro h
      exact ⟨h 0 trivial, h 1 trivial⟩
  rw [he, ← Measure.map_apply hm.measurable hC, hm.map_eq]
  simp [C, volume_pi, Measure.pi_pi, Real.volume_Icc]

private theorem faceTriangle_volume :
    (volume (faceSquare ∩ {x : FacePlane | x 1 ≤ x 0})).toReal = 1/2 := by
  let T := faceSquare ∩ {x : FacePlane | x 1 ≤ x 0}
  let U := faceSquare ∩ {x : FacePlane | x 0 ≤ x 1}
  let d : FacePlane := WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ))
  let J (x : FacePlane) := d - x
  have hj : Isometry J := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have h : J x - J y = -(x-y) := by dsimp [J]; abel
    rw [h, norm_neg]
  have hval (x : FacePlane) (i : Fin 2) : J x i = 1 - x i := rfl
  have hJU (x : FacePlane) : J x ∈ U ↔ x ∈ T := by
    change (((0 ≤ J x 0 ∧ J x 0 ≤ 1) ∧ (0 ≤ J x 1 ∧ J x 1 ≤ 1)) ∧
      J x 0 ≤ J x 1) ↔ (((0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1)) ∧ x 1 ≤ x 0)
    simp only [hval]
    constructor <;> rintro ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩,h₅⟩ <;>
      refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩ <;> linarith
  have he : J '' T = U := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hJU _).2 hx
    · intro hy
      have h : J (J y) = y := by dsimp [J]; abel
      exact ⟨J y,(hJU _).1 (h.symm ▸ hy),h⟩
  have hTU : volume U = volume T := by
    rw [← he, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    exact hj.euclideanHausdorffMeasure_image T
  have hun : T ∪ U = faceSquare := by
    ext x
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hx
      rcases le_total (x 1) (x 0) with h | h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  let D : FacePlane →ₗ[ℝ] FacePlane :=
    { toFun := fun z => WithLp.toLp 2 (fun _ : Fin 2 => z 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hD : LinearMap.det D = 0 := by
    rw [face_det_two]
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    change (e 0) 0 * (e 1) 0 - (e 1) 0 * (e 0) 0 = 0
    ring
  have hnull : volume (D '' (Set.univ : Set FacePlane)) = 0 := by
    rw [Measure.addHaar_image_linearMap, hD]
    simp
  have hdis : AEDisjoint volume T U := by
    apply measure_mono_null _ hnull
    rintro x ⟨h₁,h₂⟩
    have hx : x 0 = x 1 := le_antisymm h₂.2 h₁.2
    refine ⟨x,Set.mem_univ _,?_⟩
    ext i
    fin_cases i
    · rfl
    · exact hx
  have hU : MeasurableSet U := by
    have hm (i : Fin 2) : Measurable (fun x : FacePlane => x i) := by fun_prop
    exact ((measurableSet_Icc.preimage (hm 0)).inter
      (measurableSet_Icc.preimage (hm 1))).inter (measurableSet_le (hm 0) (hm 1))
  have hsum : volume (T ∪ U) = volume T + volume U :=
    measure_union₀ hdis hU.nullMeasurableSet
  rw [hun, faceSquare_volume, hTU] at hsum
  have hfin : volume T ≠ ⊤ := by
    intro ht
    simp [ht] at hsum
  have H := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfin hfin] at H
  change (volume T).toReal = 1/2
  norm_num at H
  linarith

/-- The parameter triangle has vertices `(0,0)`, `(1,0)`, `(1,1)`.
Its closed edges are included even when the projection is degenerate. -/
theorem projectedFace_triangle_price
    (u p : Space) (hu : ‖u‖ = 1)
    (F : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Space) :
    shadowArea ((fun x => p + F x) ''
      {x : EuclideanSpace ℝ (Fin 2) |
        (x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1) ∧ x 1 ≤ x 0}) u =
      |faceMixedProduct u (F (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (F (EuclideanSpace.basisFun (Fin 2) ℝ 1))| / 2 := by
  rw [projectedFace_mixedMask_price u p hu]
  change _ * (volume (faceSquare ∩ {x : FacePlane | x 1 ≤ x 0})).toReal = _
  rw [faceTriangle_volume]
  ring
```
