```lean
open Set MeasureTheory
open scoped ENNReal

namespace TwoRailSection

-- On the vertical plane through the pole line, the oblique footprint map,
-- in coordinates based at that line, is (z,y) ↦ (-v*z,y-b*z).
def chart (v b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-v,0;-b,1]

theorem chart_preimage (v b : ℝ) (hv : v ≠ 0) (B : Set VoxelPlane)
    (hB : MeasurableSet B) :
    volume ((chart v b).toLin' ⁻¹' B) = ENNReal.ofReal |v⁻¹| * volume B := by
  let M := chart v b
  have hd : M.det = -v := by simp [M, chart, Matrix.det_fin_two]
  have hn : M.det ≠ 0 := by simpa [hd] using hv
  calc
    volume (M.toLin' ⁻¹' B) = (Measure.map M.toLin' volume) B :=
      (Measure.map_apply M.toLin'.continuous_of_finiteDimensional.measurable hB).symm
    _ = _ := by
      simp [Real.map_matrix_volume_pi_eq_smul_volume_pi hn, Measure.smul_apply,
        smul_eq_mul, hd]

theorem section_charge (v b w c : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (T B C : Set VoxelPlane) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hit : ∀ p ∈ T, (chart v b).toLin' p ∈ B ∨ (chart w c).toLin' p ∈ C) :
    volume T ≤ ENNReal.ofReal |v⁻¹| * volume B + ENNReal.ofReal |w⁻¹| * volume C := by
  calc
    volume T ≤ volume (((chart v b).toLin' ⁻¹' B) ∪ ((chart w c).toLin' ⁻¹' C)) :=
      measure_mono hit
    _ ≤ _ := (measure_union_le _ _).trans_eq (by rw [chart_preimage _ _ hv B hB,
      chart_preimage _ _ hw C hC])

-- Both rails join their respective pole to X=(1,0); both exterior
-- projected poles are beyond the opposite edge x=0. Let D=1-gₓ.
-- On x=gₓ, at full branch scale t the width is D*t, and the strip
-- misses this section for D*t<r. Its integrated double area per unit
-- branch height is min(r,D)^2/D. The normalized strip cost is (1-r)^2.
theorem branch_bound (D r : ℝ) (hD : 0 < D) :
    min D (1/(1+D)) ≤ (1-r)^2 + (min r D)^2/D := by
  rcases le_total r D with h | h
  · rw [min_eq_left h]
    apply (min_le_right _ _).trans
    have hp : 0 < 1+D := by linarith
    have he : (1-r)^2+r^2/D =
        1/(1+D) + ((1+D)*r-D)^2/(D*(1+D)) := by
      field_simp [hD.ne', hp.ne'] <;> ring
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]
    apply (min_le_left _ _).trans
    rw [show D^2/D = D by field_simp]
    linarith only [sq_nonneg (1-r)]

theorem pair_bound (D h k r s S U : ℝ)
    (hD : 0 < D) (hh : 0 ≤ h) (hk : 0 ≤ k) (hs : h+k=1)
    (hstrip : h*(1-r)^2+k*(1-s)^2 ≤ S)
    (hsection : h*(min r D)^2/D + k*(min s D)^2/D ≤ U) :
    min D (1/(1+D)) ≤ S+U := by
  have h₁ := mul_le_mul_of_nonneg_left (branch_bound D r hD) hh
  have h₂ := mul_le_mul_of_nonneg_left (branch_bound D s hD) hk
  have he : h*min D (1/(1+D)) + k*min D (1/(1+D)) = min D (1/(1+D)) := by
    rw [← add_mul, hs, one_mul]
  linarith only [h₁, h₂, he, hstrip, hsection]

theorem strict_interior (D : ℝ) (h₁ : 1/2 < D) (h₂ : D < 1) :
    (1/2 : ℝ) < min D (1/(1+D)) := by
  refine lt_min h₁ ((lt_div_iff₀ (by linarith : 0 < 1+D)).2 ?_)
  linarith

end TwoRailSection
```
