```lean
set_option maxHeartbeats 1600000 in
theorem planeChart_hausdorff_jacobian
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Space)
    (hL : Function.Injective L) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure.euclideanHausdorffMeasure 2 (L '' s) =
      ENNReal.ofReal (Real.sqrt (L.adjoint.comp L).det) * volume s := by
  let V := EuclideanSpace ℝ (Fin 2)
  let B : V ≃ₗ[ℝ] L.range := LinearEquiv.ofInjective L hL
  let I : L.range ≃ₗᵢ[ℝ] V := by
    exact (stdOrthonormalBasis ℝ L.range).repr.trans
      (((stdOrthonormalBasis ℝ V).reindex (finCongr B.finrank_eq)).repr.symm)
  let T : V ≃ₗ[ℝ] V := B.trans I.toLinearEquiv
  let j : V → Space := fun y => (I.symm y : L.range).val
  have hj : Isometry j := by
    intro x y
    exact I.symm.isometry x y
  have hjT (x : V) : j (T x) = L x := by
    exact congrArg Subtype.val (I.symm_apply_apply (B x))
  have hinner (x y : V) : inner ℝ (T x) (T y) = inner ℝ (L x) (L y) := by
    change inner ℝ (I (B x)) (I (B y)) = inner ℝ (B x) (B y)
    exact I.inner_map_map _ _
  have hGram : L.adjoint.comp L = T.toLinearMap.adjoint.comp T.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right]
    exact (hinner _ _).symm
  have hdet : T.toLinearMap.adjoint.det = T.toLinearMap.det := by
    first
    | solve | simp
    | let b := stdOrthonormalBasis ℝ V
      have hm : LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap.adjoint =
          (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).conjTranspose := by
        first | exact? | simp
      simpa using congrArg Matrix.det hm
  have hJac : Real.sqrt (L.adjoint.comp L).det = |T.toLinearMap.det| := by
    rw [hGram, LinearMap.det_comp, hdet, ← sq, Real.sqrt_sq_eq_abs]
  have himage : L '' s = j '' (T '' s) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T x, ⟨x, hx, rfl⟩, hjT x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hjT x).symm⟩
  have hiso (a : Set V) :
      Measure.euclideanHausdorffMeasure 2 (j '' a) =
        Measure.euclideanHausdorffMeasure 2 a := by
    first
    | exact?
    | unfold Measure.euclideanHausdorffMeasure
      simp only [Measure.smul_apply, smul_eq_mul]
      congr 1
      exact?
  have hvol : (Measure.euclideanHausdorffMeasure 2 : Measure V) = volume := by
    have hd : Module.finrank ℝ V = 2 := by simp [V]
    have h : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ V) : Measure V) =
        volume := by
      first | exact? | symm; exact?
    simpa only [hd] using h
  rw [himage, hiso, hvol, hJac]
  change volume (T.toLinearMap '' s) = ENNReal.ofReal |T.toLinearMap.det| * volume s
  first
  | exact Measure.addHaar_image_linearMap volume T.toLinearMap s
  | exact?
```
