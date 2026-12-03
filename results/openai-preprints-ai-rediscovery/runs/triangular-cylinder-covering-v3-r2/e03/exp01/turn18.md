```lean
open scoped ENNReal

theorem capSlice_affine_cdf (μ : Measure VoxelPlane)
    (hμ : ∀ a b q : ℝ, a^2+b^2=1 →
      μ {z | a*z 0+b*z 1 < q} = ENNReal.ofReal (min 1 (max (q+1) 0 / 2)))
    (a b c s q : ℝ) (hab : a^2+b^2=1) (hs : 0 < s) :
    μ {z | c+s*(a*z 0+b*z 1) < q} =
      ENNReal.ofReal (min 1 (max (q-(c-s)) 0 / (2*s))) := by
  have heq : {z : VoxelPlane | c+s*(a*z 0+b*z 1) < q} =
      {z | a*z 0+b*z 1 < (q-c)/s} := by
    ext z
    change c+s*(a*z 0+b*z 1) < q ↔ a*z 0+b*z 1 < (q-c)/s
    rw [lt_div_iff₀ hs]
    constructor <;> intro h <;> linarith only [h, mul_comm s (a*z 0+b*z 1)]
  rw [heq,hμ _ _ _ hab]
  have hid : (q-c)/s+1 = (q-(c-s))/s := by field_simp; ring
  rw [hid]
  by_cases hn : 0 ≤ q-(c-s)
  · rw [max_eq_left hn, max_eq_left (div_nonneg hn hs.le)]
    congr 2
    ring
  · rw [max_eq_right (not_le.mp hn).le,
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (not_le.mp hn).le hs.le)]
    simp

theorem capSlice_three_marginals (μ : Measure VoxelPlane)
    (hμ : ∀ a b q : ℝ, a^2+b^2=1 →
      μ {z | a*z 0+b*z 1 < q} = ENNReal.ofReal (min 1 (max (q+1) 0 / 2)))
    (p j k w : ℝ) (hw : 0 < w) :
    let U := fun z : VoxelPlane => p+w*z 0
    let V := fun z : VoxelPlane => j+w*(-z 0+Real.sqrt 2*z 1)/2
    let W := fun z : VoxelPlane => k+w*(-z 0-Real.sqrt 2*z 1)/2
    let s := Real.sqrt 3*w/2
    (∀ q, μ {z | U z < q} = ENNReal.ofReal (min 1 (max (q-(p-w)) 0 / (2*w)))) ∧
    (∀ q, μ {z | V z < q} ≤ ENNReal.ofReal ((5/4)*max (q-(j-s)) 0 / (2*w))) ∧
    (∀ q, μ {z | W z < q} ≤ ENNReal.ofReal ((5/4)*max (q-(k-s)) 0 / (2*w))) := by
  have h₃ : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq₂ : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hsq₃ : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  let s := Real.sqrt 3*w/2
  have hs : 0 < s := by dsimp [s]; positivity
  have side (b c q : ℝ) (hb : b^2=2) :
      μ {z : VoxelPlane | c+w*(-z 0+b*z 1)/2 < q} ≤
        ENNReal.ofReal ((5/4)*max (q-(c-s)) 0 / (2*w)) := by
    have hab : (-1/Real.sqrt 3)^2+(b/Real.sqrt 3)^2=1 := by
      rw [div_pow, div_pow, hb, hsq₃]
      norm_num
    have hid (z : VoxelPlane) : c+w*(-z 0+b*z 1)/2 =
        c+s*((-1/Real.sqrt 3)*z 0+(b/Real.sqrt 3)*z 1) := by
      dsimp [s]
      field_simp [h₃.ne'] <;> ring
    simp_rw [hid]
    rw [capSlice_affine_cdf μ hμ _ _ _ _ _ hab hs]
    apply ENNReal.ofReal_le_ofReal
    apply (min_le_right _ _).trans
    apply (div_le_div_iff₀ (by positivity : 0 < 2*s) (by positivity : 0 < 2*w)).mpr
    have hroot : 8/5 ≤ Real.sqrt 3 := by
      by_contra! h
      nlinarith only [hsq₃, mul_pos (sub_pos.mpr h) (show 0 < 8/5+Real.sqrt 3 by linarith)]
    have hmul := mul_le_mul_of_nonneg_right hroot
      (mul_nonneg (le_max_right (q-(c-s)) 0) hw.le)
    dsimp only [s] at hmul ⊢
    linarith only [hmul]
  dsimp only
  refine ⟨?_, fun q => side (Real.sqrt 2) j q hsq₂, ?_⟩
  · intro q
    simpa using capSlice_affine_cdf μ hμ 1 0 p w q (by norm_num) hw
  · intro q
    simpa only [neg_mul, ← sub_eq_add_neg] using
      side (-(Real.sqrt 2)) k q (by rwa [neg_sq])

#check Convex.sum_mem
#check convex_convexHull
#check subset_convexHull
#check Fin.sum_univ_four
```
