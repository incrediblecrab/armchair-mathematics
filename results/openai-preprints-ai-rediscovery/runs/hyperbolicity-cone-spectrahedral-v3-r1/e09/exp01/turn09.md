```lean
theorem fibre_glueQ_scaleVec {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (v : m → ℝ) (r : ℝ) : glueQ A (r • v) = r^2 * glueQ A v := by
  simp only [glueQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fibre_glueQ_sub {m : Type*} [Fintype m] (A B : Matrix m m ℝ)
    (v : m → ℝ) : glueQ (A - B) v = glueQ A v - glueQ B v := by
  simp [glueQ, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem fibre_psd_contact {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.PosSemidef)
    (hcut : ∀ s : ℝ, 0 < s → ¬ (A - s • (1 : Matrix m m ℝ)).PosSemidef) :
    ∃ w : m → ℝ, w ≠ 0 ∧ A.mulVec w = 0 := by
  classical
  by_contra! h
  let Z := Metric.sphere (0 : m → ℝ) 1
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F : ℝ × Z → ℝ := fun q =>
    glueQ A q.2.val - q.1 * glueQ (1 : Matrix m m ℝ) q.2.val
  have hF : Continuous F := by dsimp [F, glueQ]; fun_prop
  have h0 (z : Z) : 0 < F (0,z) := by
    have hz : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere] using z.property
    have hn : z.val ≠ 0 := by intro he; simp [he] at hz
    have hp := hA.dotProduct_mulVec_nonneg z.val
    have hne := mt (hA.dotProduct_mulVec_zero_iff (x := z.val)).mp (h z.val hn)
    simpa [F, glueQ_eq] using lt_of_le_of_ne hp (Ne.symm hne)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (faceSchur_pos_near F hF h0)
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsball : s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    dsimp [s]; linarith
  have hall : ∀ z : Z, 0 < F (s,z) := hball hsball
  apply hcut s hs
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    have hij : A j i = A i j := congrFun (congrFun hA.isHermitian i) j
    change A j i - s * (1 : Matrix m m ℝ) j i = A i j - s * (1 : Matrix m m ℝ) i j
    simp [hij, Matrix.one_apply, eq_comm]
  · intro v
    rw [← glueQ_eq, fibre_glueQ_sub, glueQ_smul]
    by_cases hv : v = 0
    · simp [hv, glueQ]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ Z := by
      change u ∈ Metric.sphere (0 : m → ℝ) 1
      simpa [Metric.mem_sphere, u, norm_smul, Real.norm_eq_abs, abs_of_pos hn,
        inv_mul_cancel₀ hn.ne']
    have hh := hall ⟨u, hu⟩
    change 0 < glueQ A (‖v‖⁻¹ • v) - s * glueQ (1 : Matrix m m ℝ) (‖v‖⁻¹ • v) at hh
    rw [fibre_glueQ_scaleVec, fibre_glueQ_scaleVec] at hh
    exact (pos_of_mul_pos_right (show 0 < ‖v‖⁻¹^2 *
      (glueQ A v - s * glueQ (1 : Matrix m m ℝ) v) by linarith only [hh])
      (sq_nonneg _)).le

#check Finset.sum_mul_sq_le_sq_mul_sq
#check Matrix.vecMulVec_mul_vecMulVec
#check Matrix.mulVec_vecMulVec
#check Matrix.vecMulVec_mulVec
#check Matrix.posSemidef_conjTranspose_mul_self
```
