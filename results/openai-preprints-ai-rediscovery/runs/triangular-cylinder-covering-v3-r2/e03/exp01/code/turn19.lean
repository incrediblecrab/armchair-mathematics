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

-- The layer comparison gives three inequalities. These are precisely the
-- nonnegativity tests for the three old vertex weights; the apex weight is r.
theorem capPyramid_mem_of_layer (H : Set (Fin 3 → ℝ)) (hH : Convex ℝ H)
    (A B C e r y t : ℝ) (hs : A+B+C = 1) (hr : 0 ≤ r)
    (hU : r*A ≤ 1-t) (hV : r*B ≤ (t+y)/2) (hW : r*C ≤ (t-y)/2)
    (h₀ : ![1,0,0] ∈ H) (h₁ : ![0,1,1] ∈ H) (h₂ : ![0,-1,1] ∈ H)
    (h₃ : ![A+e,B-C,B+C] ∈ H) :
    ![1-t+e*r,y,t] ∈ H := by
  let Z : Fin 4 → (Fin 3 → ℝ) :=
    ![![1,0,0], ![0,1,1], ![0,-1,1], ![A+e,B-C,B+C]]
  let w : Fin 4 → ℝ := ![1-t-r*A, (t+y)/2-r*B, (t-y)/2-r*C, r]
  have hw (i : Fin 4) (_ : i ∈ (Finset.univ : Finset (Fin 4))) : 0 ≤ w i := by
    fin_cases i <;> simp [w] <;> linarith
  have hZ (i : Fin 4) (_ : i ∈ (Finset.univ : Finset (Fin 4))) : Z i ∈ H := by
    fin_cases i <;> simp [Z,h₀,h₁,h₂,h₃]
  have hsum : ∑ i : Fin 4, w i = 1 := by
    have hh : r*(A+B+C) = r := by rw [hs,mul_one]
    simp [Fin.sum_univ_four,w] <;> linarith only [hh]
  have hvec : ∑ i : Fin 4, w i • Z i = ![1-t+e*r,y,t] := by
    funext j
    fin_cases j <;>
      simp [Fin.sum_univ_four,w,Z,Pi.smul_apply,smul_eq_mul] <;> ring
  rw [← hvec]
  exact hH.sum_mem hw hsum hZ

-- The reference tetrahedron extends the two positive axial endpoints by e.
-- Its whole lower projected triangle lies in the disk, and every ball chord
-- above that triangle fits between its x-faces. Swapping x,y and t,1-t
-- gives the upper half.
theorem capReference_lower_chords (e t y : ℝ) (he : 0 ≤ e)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hy : -t ≤ y) (hy' : y ≤ (1+e)*t) :
    (y-e/4)^2+(t-1/2)^2 ≤ (1/2+e/4)^2 ∧
    ∀ x : ℝ, |x-e/4| ≤ 1/2+e/4 →
      -(1-t) ≤ x ∧ x ≤ (1+e)*(1-t) := by
  have het := mul_le_mul_of_nonneg_left ht' he
  have hsq : (y-e/4)^2 ≤ (t+e/4)^2 :=
    sq_le_sq' (by linarith) (by linarith)
  constructor
  · have hh := mul_nonpos_of_nonpos_of_nonneg
      (show t-1/2 ≤ 0 by linarith) (show 0 ≤ 2*t+e/2 by linarith)
    nlinarith only [hsq,hh]
  · intro x hx
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    have hh := mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ 1-t by linarith) (show 0 ≤ 1+e by linarith)
    exact ⟨by linarith, by linarith⟩



end Problem
