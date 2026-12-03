import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


-- from e01/library/l00
theorem fiberMass_threeDirectionObstruction :
    ∃ f : Fin 3 → ℝ, (∀ i, f i ∈ Icc (0 : ℝ) 1) ∧
      1 ≤ ∑ i, (3 * f i - 2 * f i * Real.sqrt (f i)) ∧
      (∑ i, f i) < 1 / 2 := by
  refine ⟨fun _ => 4 / 25, fun _ => ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hs : Real.sqrt (4 / 25 : ℝ) = 2 / 5 := by
      rw [show (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    norm_num [hs, Finset.sum_const]
  · norm_num

-- from e02/library/l00
open Set MeasureTheory
open scoped ENNReal

abbrev VoxelPlane := Fin 2 → ℝ

noncomputable def voxelMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1/2, 1/2; -1/2, 1/2], !![1/2, 1/2; 1/2, 3/2],
    !![-1/2, 1/2; 1/2, 3/2]]

theorem voxel_sorted_cover (B : Fin 3 → Set VoxelPlane)
    (h : ∀ s x y : ℝ, 0 ≤ s → s ≤ 1 → 2*s ≤ x → x ≤ s+1 →
      0 ≤ y → y ≤ s → ![s,y] ∈ B 0 ∨ ![s,x] ∈ B 1 ∨ ![y,x] ∈ B 2)
    (q : VoxelPlane) (ha : 0 ≤ q 0) (hb : q 1 ≤ 1) (hord : q 0 ≤ q 1) :
    ∃ i : Fin 3, (voxelMatrix i).mulVec q ∈ B i := by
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

private theorem voxel_preimage_volume (M : Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set VoxelPlane) (hS : MeasurableSet S) (hd : M.det ≠ 0) :
    volume (M.toLin' ⁻¹' S) = ENNReal.ofReal |M.det⁻¹| * volume S := by
  calc
    volume (M.toLin' ⁻¹' S) = (Measure.map M.toLin' volume) S :=
      (Measure.map_apply M.toLin'.continuous_of_finiteDimensional.measurable hS).symm
    _ = _ := by
      simp only [Real.map_matrix_volume_pi_eq_smul_volume_pi hd, Measure.smul_apply,
        smul_eq_mul]

private noncomputable def voxelSwap : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]

private theorem voxelSwap_apply (q : VoxelPlane) :
    voxelSwap.toLin' q = ![q 1, q 0] := by
  funext j
  fin_cases j <;>
    simp [voxelSwap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem voxel_three_direction_area (B : Fin 3 → Set VoxelPlane)
    (hB : ∀ i, MeasurableSet (B i))
    (h : ∀ s x y : ℝ, 0 ≤ s → s ≤ 1 → 2*s ≤ x → x ≤ s+1 →
      0 ≤ y → y ≤ s → ![s,y] ∈ B 0 ∨ ![s,x] ∈ B 1 ∨ ![y,x] ∈ B 2) :
    (1 : ℝ≥0∞) ≤ 2 * (2 * volume (B 0) + 2 * volume (B 1) + volume (B 2)) := by
  let A : Fin 3 → Set VoxelPlane := fun i => (voxelMatrix i).toLin' ⁻¹' B i
  let C : Set VoxelPlane := ⋃ i, A i
  have hC : MeasurableSet C := by
    apply MeasurableSet.iUnion
    intro i
    exact (hB i).preimage (voxelMatrix i).toLin'.continuous_of_finiteDimensional.measurable
  have hin (q : VoxelPlane) (ha : 0 ≤ q 0) (hb : q 1 ≤ 1) (ho : q 0 ≤ q 1) :
      q ∈ C := by
    obtain ⟨i, hi⟩ := voxel_sorted_cover B h q ha hb ho
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change (voxelMatrix i).toLin' q ∈ B i
    simpa only [Matrix.toLin'_apply] using hi
  have hsub : Icc (0 : VoxelPlane) 1 ⊆ C ∪ (voxelSwap.toLin' ⁻¹' C) := by
    intro q hq
    rcases le_total (q 0) (q 1) with ht | ht
    · exact Or.inl (hin q (hq.1 0) (hq.2 1) ht)
    · apply Or.inr
      change voxelSwap.toLin' q ∈ C
      rw [voxelSwap_apply]
      exact hin ![q 1, q 0] (hq.1 1) (hq.2 0) ht
  have hswap : volume (voxelSwap.toLin' ⁻¹' C) = volume C := by
    have hd : voxelSwap.det = -1 := by norm_num [voxelSwap, Matrix.det_fin_two]
    rw [voxel_preimage_volume voxelSwap C hC (by norm_num [hd]), hd] <;> norm_num
  have hpre (i : Fin 3) : volume (A i) =
      (![2,2,1] : Fin 3 → ℝ≥0∞) i * volume (B i) := by
    have hd : (voxelMatrix i).det ≠ 0 := by
      fin_cases i <;> norm_num [voxelMatrix, Matrix.det_fin_two]
    change volume ((voxelMatrix i).toLin' ⁻¹' B i) = _
    rw [voxel_preimage_volume (voxelMatrix i) (B i) (hB i) hd]
    fin_cases i <;> norm_num [voxelMatrix, Matrix.det_fin_two]
  have hu : volume C ≤ ∑ i, volume (A i) := measure_iUnion_fintype_le volume A
  calc
    (1 : ℝ≥0∞) = volume (Icc (0 : VoxelPlane) 1) := by simp [Real.volume_Icc_pi]
    _ ≤ volume (C ∪ (voxelSwap.toLin' ⁻¹' C)) := measure_mono hsub
    _ ≤ volume C + volume (voxelSwap.toLin' ⁻¹' C) := measure_union_le _ _
    _ = volume C + volume C := by rw [hswap]
    _ ≤ (∑ i, volume (A i)) + ∑ i, volume (A i) := add_le_add hu hu
    _ = _ := by simp [hpre, Fin.sum_univ_three, two_mul, add_assoc]

-- from e02/library/l01
set_option maxHeartbeats 1000000 in
theorem fiberSegment_start_zero (M r : ℝ) (hM : 0 ≤ M) (hM' : M ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let L := 1 - M*r
    let x := L*(1/2-M)/(1-M)
    L*(1+r)/2 + 1/2 - x - (1-r)*(1/4-x^2)/(2*L) ≤ 1 := by
  let L := 1 - M*r
  let x := L*(1/2-M)/(1-M)
  let R := L*(1+r)/2 + 1/2 - x - (1-r)*(1/4-x^2)/(2*L)
  change R ≤ 1
  have hs : 0 ≤ 1-r := by linarith
  have ht : 0 ≤ 1-2*M := by linarith
  have hu : 0 < 1-M := by linarith
  have hmr : M*r ≤ M := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr' hM
  have hL : 0 < L := by dsimp only [L]; linarith
  have hn : 1-M*r ≠ 0 := ne_of_gt hL
  let B := 4*(1-2*M)^3 + (4+3*(1-r))*(2*M)*(1-2*M)^2
    + ((4+6*(1-r)+3*(1-r)^2)/4)*(2*M)^2*(1-2*M)
    + ((1-r)^2/4)*(2*M)^3
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hid : (1-R)*(8*(1-M)^2*L) = (1-r)*B := by
    dsimp only [R, x, L, B]
    field_simp [ne_of_gt hu, hn] <;> ring
  have hf : 0 < 8*(1-M)^2*L := by positivity
  by_contra! hh
  have hneg := mul_neg_of_neg_of_pos (show 1-R < 0 by linarith only [hh]) hf
  rw [hid] at hneg
  exact (not_lt_of_ge (mul_nonneg hs hB)) hneg

-- from e02/library/l02
set_option maxHeartbeats 1000000 in
theorem fiberSegment_start_half (M r : ℝ) (hM : 0 ≤ M) (hM' : M ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let D := 1/2 + M*(1-r)
    D*(1+r)/2 + M - (1-r)*M^2/(2*D) ≤ 1 := by
  let D := 1/2 + M*(1-r)
  let R := D*(1+r)/2 + M - (1-r)*M^2/(2*D)
  change R ≤ 1
  have hs : 0 ≤ 1-r := by linarith
  have ht : 0 ≤ 1/2-M := by linarith
  have hu : 0 ≤ 2-r := by linarith
  have hD : 0 < D := by dsimp only [D]; positivity
  have hn : (1/2 : ℝ) + M*(1-r) ≠ 0 := ne_of_gt hD
  let B := (1-r)^3/4 + (1/2-M) *
    (r*(2-r) + (1/2+M)*((1-r)+(1+r)*(1-r)^2))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hid : (1-R)*(2*D) = B := by
    dsimp only [R, D, B]
    field_simp [hn] <;> ring
  have hf : 0 < 2*D := by positivity
  by_contra! hh
  have hneg := mul_neg_of_neg_of_pos (show 1-R < 0 by linarith only [hh]) hf
  rw [hid] at hneg
  exact (not_lt_of_ge hB) hneg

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



end Problem
