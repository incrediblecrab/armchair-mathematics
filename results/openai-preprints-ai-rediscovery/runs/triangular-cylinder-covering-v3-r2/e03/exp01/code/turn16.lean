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

noncomputable def capRadialWeight (z : VoxelPlane) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (Real.pi * Real.sqrt (1 - (z 0)^2 - (z 1)^2)))

theorem capRadial_line (chord : ∀ R : ℝ, 0 < R →
    (∫⁻ y : ℝ in Ioo (-R) R,
      ENNReal.ofReal (1 / (Real.pi * Real.sqrt (R^2-y^2)))) = 1) (q : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal (1 / (Real.pi * Real.sqrt (q-y^2)))) =
      if 0 < q then 1 else 0 := by
  by_cases hq : 0 < q
  · rw [if_pos hq]
    let R := Real.sqrt q
    have hR : 0 < R := Real.sqrt_pos.mpr hq
    have hsq : R^2 = q := Real.sq_sqrt hq.le
    rw [← hsq, ← chord R hR, ← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Ioo (-R) R
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have h : R^2-y^2 ≤ 0 := by
        by_cases hleft : y ≤ -R
        · nlinarith only [mul_self_le_mul_self hR.le (show R ≤ -y by linarith)]
        · have hright : R ≤ y := by
            by_contra! hh
            exact hy ⟨lt_of_not_ge hleft, hh⟩
          nlinarith only [mul_self_le_mul_self hR.le hright]
      simp [Real.sqrt_eq_zero_of_nonpos h]
  · have hh (y : ℝ) : Real.sqrt (q-y^2) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg y])
    simp [hh, hq]

theorem capRadial_first_marginal (chord : ∀ R : ℝ, 0 < R →
    (∫⁻ y : ℝ in Ioo (-R) R,
      ENNReal.ofReal (1 / (Real.pi * Real.sqrt (R^2-y^2)))) = 1)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : VoxelPlane, F (z 0) * capRadialWeight z) =
      ∫⁻ x in Ioo (-1 : ℝ) 1, F x := by
  let G := fun z : ℝ × ℝ => F z.1 *
    ENNReal.ofReal (1 / (Real.pi * Real.sqrt (1-z.1^2-z.2^2)))
  have hG : Measurable G := by dsimp [G]; fun_prop
  calc
    _ = ∫⁻ p : ℝ × ℝ, G p :=
      (volume_preserving_finTwoArrow ℝ).lintegral_comp hG
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, G (x,y) := by
      rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod G hG.aemeasurable]
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro x
      dsimp only [G]
      rw [lintegral_const_mul _ (by fun_prop), capRadial_line chord]
      by_cases hx : x ∈ Ioo (-1 : ℝ) 1
      · have hp : 0 < 1-x^2 := by
          nlinarith only [mul_pos (show 0 < 1+x by linarith [hx.1])
            (show 0 < 1-x by linarith [hx.2])]
        simp [hp, hx]
      · have hp : ¬ 0 < 1-x^2 := by
          intro h
          apply hx
          constructor
          · by_contra! hl
            nlinarith only [h,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1)
              (show 1 ≤ -x by linarith)]
          · by_contra! hr
            nlinarith only [h,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hr]
        simp [hp, hx]

theorem capRadial_rotate (a b : ℝ) (hab : a^2+b^2=1)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : VoxelPlane, F (a*z 0+b*z 1) * capRadialWeight z) =
      ∫⁻ z : VoxelPlane, F (z 0) * capRadialWeight z := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;-b,a]
  have hdet : M.det = 1 := by
    simp [M, Matrix.det_fin_two]
    nlinarith only [hab]
  have hmp : MeasurePreserving M.toLin' volume volume := by
    refine ⟨M.toLin'.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]
    simp
  let G := fun z : VoxelPlane => F (z 0) * capRadialWeight z
  have hG : Measurable G := by dsimp [G,capRadialWeight]; fun_prop
  rw [← hmp.lintegral_comp hG]
  apply lintegral_congr
  intro z
  have h0 : M.toLin' z 0 = a*z 0+b*z 1 := by
    simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : M.toLin' z 1 = -b*z 0+a*z 1 := by
    simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs : (M.toLin' z 0)^2+(M.toLin' z 1)^2 = (z 0)^2+(z 1)^2 := by
    rw [h0,h1]
    linear_combination ((z 0)^2+(z 1)^2)*hab
  dsimp only [G,capRadialWeight]
  rw [show 1-(M.toLin' z 0)^2-(M.toLin' z 1)^2 = 1-(z 0)^2-(z 1)^2 by linarith, h0]

noncomputable def capDiskLaw : Measure VoxelPlane :=
  ENNReal.ofReal (1/2 : ℝ) • volume.withDensity capRadialWeight

theorem capDiskLaw_cdf (chord : ∀ R : ℝ, 0 < R →
    (∫⁻ y : ℝ in Ioo (-R) R,
      ENNReal.ofReal (1 / (Real.pi * Real.sqrt (R^2-y^2)))) = 1)
    (a b q : ℝ) (hab : a^2+b^2=1) :
    capDiskLaw {z | a*z 0+b*z 1 < q} =
      ENNReal.ofReal (min 1 (max (q+1) 0 / 2)) := by
  let S : Set VoxelPlane := {z | a*z 0+b*z 1 < q}
  let F : ℝ → ℝ≥0∞ := (Iio q).indicator (fun _ => 1)
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hF : Measurable F := measurable_const.indicator measurableSet_Iio
  have hInt : (∫⁻ z in S, capRadialWeight z) =
      volume (Ioo (-1 : ℝ) (min 1 q)) := by
    calc
      _ = ∫⁻ z : VoxelPlane, F (a*z 0+b*z 1) * capRadialWeight z := by
        rw [← lintegral_indicator hS]
        apply lintegral_congr
        intro z
        by_cases hz : a*z 0+b*z 1 < q <;> simp [F,S,hz]
      _ = ∫⁻ z : VoxelPlane, F (z 0) * capRadialWeight z :=
        capRadial_rotate a b hab F hF
      _ = ∫⁻ x in Ioo (-1 : ℝ) 1, F x := capRadial_first_marginal chord F hF
      _ = _ := by
        dsimp only [F]
        rw [lintegral_indicator measurableSet_Iio, lintegral_const,
          Measure.restrict_apply_univ, one_mul, Measure.restrict_apply measurableSet_Iio]
        congr 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, lt_min_iff]
        tauto
  change (ENNReal.ofReal (1/2 : ℝ) • volume.withDensity capRadialWeight) S = _
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS, hInt, Real.volume_Ioo]
  by_cases hq : q ≤ -1
  · rw [min_eq_right (by linarith : q ≤ 1), max_eq_right (by linarith : q+1 ≤ 0),
      ENNReal.ofReal_eq_zero.mpr (by linarith : q - -1 ≤ 0)]
    norm_num
  · rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    congr 1
    simp only [min_def, max_def]
    split_ifs <;> linarith



end Problem
