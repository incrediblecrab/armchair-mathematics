```lean
noncomputable def sweepKernel (F : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.pi * Real.sqrt F)⁻¹)

def SweepKernelLaw : Prop := ∀ H Q z : ℝ, 0 < Q →
  (∫⁻ x : ℝ, sweepKernel (H-Q*(x-z)^2)) =
    if 0 < H then ENNReal.ofReal (Real.sqrt Q)⁻¹ else 0

def sweepField (A B k X Y R x y : ℝ) : ℝ :=
  (A^2*B^2-k^2)*R^2 -
    (A^2*(x-X)^2+2*k*(x-X)*(y-Y)+B^2*(y-Y)^2)

theorem sweep_ellipse_strip_mass (law : SweepKernelLaw)
    (A B k X Y R W H : ℝ) (hA : 0 < A) (hB : 0 < B) (hR : 0 ≤ R)
    (hD : 0 < A^2*B^2-k^2) (hW : |X|+B*R ≤ W) (hH : |Y|+H ≤ A*R) :
    (∫⁻ y : ℝ in Ioo (-H) H, ∫⁻ x : ℝ in Ioo (-W) W,
      sweepKernel (sweepField A B k X Y R x y)) = ENNReal.ofReal (2*H/A) := by
  let D := A^2*B^2-k^2
  let F := sweepField A B k X Y R
  have xSupport (x y : ℝ) (hf : 0 < F x y) : x ∈ Ioo (-W) W := by
    change 0 < (A^2*B^2-k^2)*R^2 -
      (A^2*(x-X)^2+2*k*(x-X)*(y-Y)+B^2*(y-Y)^2) at hf
    have hsq : (x-X)^2 < (B*R)^2 := by
      by_contra! h
      nlinarith only [mul_pos (sq_pos_of_pos hB) hf, mul_le_mul_of_nonneg_left h hD.le,
        sq_nonneg (k*(x-X)+B^2*(y-Y))]
    have hdist : |x-X| < B*R := by
      simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg hB.le hR)] using
        Real.sqrt_lt_sqrt (sq_nonneg (x-X)) hsq
    exact ⟨by linarith only [(abs_lt.mp hdist).1,neg_abs_le X,hW],
      by linarith only [(abs_lt.mp hdist).2,le_abs_self X,hW]⟩
  have fiber (y : ℝ) (hy : y ∈ Ioo (-H) H) :
      (∫⁻ x : ℝ in Ioo (-W) W, sweepKernel (F x y)) = ENNReal.ofReal A⁻¹ := by
    let T := D*(R^2-(y-Y)^2/A^2)
    let z := X-k*(y-Y)/A^2
    have ht : |y-Y| < A*R := calc
      _ ≤ |y|+|Y| := abs_sub _ _
      _ < H+|Y| := by linarith only [show |y| < H from abs_lt.mpr hy]
      _ ≤ A*R := by linarith only [hH]
    have hsq : (y-Y)^2 < (A*R)^2 := by
      nlinarith only [mul_pos (sub_pos.mpr (abs_lt.mp ht).2)
        (show 0 < A*R+(y-Y) by linarith only [(abs_lt.mp ht).1])]
    have htpos : 0 < T := by
      apply mul_pos hD
      apply sub_pos.mpr
      exact (div_lt_iff₀ (sq_pos_of_pos hA)).mpr (by linarith only [hsq])
    have complete (x : ℝ) : F x y = T-A^2*(x-z)^2 := by
      dsimp only [F,sweepField,T,D,z]
      field_simp [hA.ne'] <;> ring
    calc
      _ = ∫⁻ x : ℝ, sweepKernel (F x y) := by
        rw [← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ Ioo (-W) W
        · exact indicator_of_mem hx _
        · have hf : F x y ≤ 0 := le_of_not_gt (fun h => hx (xSupport x y h))
          simp [indicator_of_notMem hx,sweepKernel,Real.sqrt_eq_zero_of_nonpos hf]
      _ = _ := by
        simp_rw [complete]
        rw [law T (A^2) z (sq_pos_of_pos hA),if_pos htpos,Real.sqrt_sq hA.le]
  change (∫⁻ y in Ioo (-H) H, ∫⁻ x in Ioo (-W) W, sweepKernel (F x y)) = _
  calc
    _ = ∫⁻ _ : ℝ in Ioo (-H) H, ENNReal.ofReal A⁻¹ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -H) (b := H))]
        with y hy
      exact fiber y hy
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le)]
      congr 1
      ring

theorem sweep_quadratic_line_budget (law : SweepKernelLaw)
    (Q a b speed : ℝ) (hs : 0 < speed) (hQ : speed^2 ≤ Q) :
    ENNReal.ofReal speed *
      (∫⁻ x : ℝ, sweepKernel (b+a*x-Q*x^2)) ≤ 1 := by
  have hpos : 0 < Q := (sq_pos_of_pos hs).trans_le hQ
  let z := a/(2*Q)
  let H := b+Q*z^2
  have hF (x : ℝ) : b+a*x-Q*x^2=H-Q*(x-z)^2 := by
    dsimp only [H,z]
    field_simp [hpos.ne'] <;> ring
  simp_rw [hF]
  rw [law H Q z hpos]
  split_ifs
  · rw [← ENNReal.ofReal_mul hs.le,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_mul_inv,div_le_one (Real.sqrt_pos.mpr hpos)]
    simpa only [Real.sqrt_sq hs.le] using Real.sqrt_le_sqrt hQ
  · simp

theorem sweep_affine_trace (A B k X Y R vx vy vr p q : ℝ) :
    let Q := A^2*vx^2+2*k*vx*vy+B^2*vy^2-(A^2*B^2-k^2)*vr^2
    ∃ b a : ℝ, ∀ t : ℝ,
      sweepField A B k X Y (R+t*vr) (p+t*vx) (q+t*vy) = b+a*t-Q*t^2 := by
  intro Q
  refine ⟨sweepField A B k X Y R p q,
    2*((A^2*B^2-k^2)*R*vr-A^2*(p-X)*vx-k*((p-X)*vy+(q-Y)*vx)-B^2*(q-Y)*vy),?_⟩
  intro t
  dsimp only [sweepField,Q]
  ring

#check MeasureTheory.lintegral_lintegral_swap
#check MeasureTheory.Measure.euclideanHausdorffMeasure
#check MeasureTheory.Measure.euclideanHausdorffMeasure_eq_volume
#check Isometry.measurePreserving_euclideanHausdorffMeasure
#check LinearIsometryEquiv.measurePreserving
#check LinearIsometryEquiv.volume_preserving
#check MeasureTheory.MeasurePreserving.lintegral_comp_emb
#check MeasureTheory.MeasurePreserving.map_eq
#check MeasureTheory.lintegral_prod
```
