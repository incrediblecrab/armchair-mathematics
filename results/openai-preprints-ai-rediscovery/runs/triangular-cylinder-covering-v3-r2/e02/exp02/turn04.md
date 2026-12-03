```lean
abbrev VoxelPlane := Fin 2 → ℝ

def voxelMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1/2, 1/2; -1/2, 1/2], !![1/2, 1/2; 1/2, 3/2],
    !![-1/2, 1/2; 1/2, 3/2]]

theorem voxelMatrix_det (i : Fin 3) :
    |(voxelMatrix i).det| = (![1/2, 1/2, 1] : Fin 3 → ℝ) i := by
  fin_cases i <;> norm_num [voxelMatrix, Matrix.det_fin_two]

-- x here is the first grid coordinate translated by +1.
-- The continuous limit of the two matchings is the sheet x = 2*s + y.
theorem voxel_sorted_cover (B : Fin 3 → Set VoxelPlane)
    (h : ∀ s x y : ℝ, 0 ≤ s → s ≤ 1 → 2*s ≤ x → x ≤ s+1 →
      0 ≤ y → y ≤ s → ![s,y] ∈ B 0 ∨ ![s,x] ∈ B 1 ∨ ![y,x] ∈ B 2)
    (q : VoxelPlane) (hq : q ∈ Icc (0 : VoxelPlane) 1) (hord : q 0 ≤ q 1) :
    ∃ i : Fin 3, (voxelMatrix i).mulVec q ∈ B i := by
  have ha := hq.1 0
  have hb := hq.2 1
  change 0 ≤ q 0 at ha
  change q 1 ≤ 1 at hb
  let s := (q 0 + q 1) / 2
  let y := (q 1 - q 0) / 2
  let x := (q 0 + 3*q 1) / 2
  have ht := h s x y (by dsimp [s]; linarith) (by dsimp [s]; linarith)
    (by dsimp [s,x]; linarith) (by dsimp [s,x]; linarith)
    (by dsimp [y]; linarith) (by dsimp [s,y]; linarith)
  have he (i : Fin 3) : (voxelMatrix i).mulVec q =
      (![![s,y], ![s,x], ![y,x]] : Fin 3 → VoxelPlane) i := by
    funext j
    fin_cases i <;> fin_cases j <;>
      simp [voxelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, s, x, y] <;> ring
  rcases ht with h₀ | h₁ | h₂
  · exact ⟨0, he 0 ▸ h₀⟩
  · exact ⟨1, he 1 ▸ h₁⟩
  · exact ⟨2, he 2 ▸ h₂⟩

#check Real.map_matrix_volume_pi_eq_smul_volume_pi
#check Real.map_linearMap_volume_pi_eq_smul_volume_pi
#check Real.volume_Icc_pi
#check Real.volume_pi_Icc
#check MeasureTheory.volume_pi
#check MeasureTheory.Measure.pi_pi
#check Matrix.det_toLin'
#check LinearMap.det_toLin'
#check Matrix.toLin'_apply
#check Matrix.continuous_mulVec
#check Matrix.measurable_mulVec
#check MeasureTheory.Measure.map_apply
#check MeasureTheory.Measure.smul_apply
#check measure_iUnion_fintype_le
#check measure_union_le
#check ENNReal.toReal_le_toReal
```
