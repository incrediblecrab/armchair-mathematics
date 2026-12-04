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

-- from e03/library/l00
theorem capSlice_loss (r l m n A B C : ℝ)
    (hr : 0 ≤ r) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hm' : r + 4 * max l 0 ≤ 5*m) (hn' : r + 4 * max l 0 ≤ 5*n)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : A+B+C=1) :
    max (r*A-l) 0 + (5/4)*(max (r*B-m) 0 + max (r*C-n) 0) ≤
      max (r-l) 0 := by
  let q := max (r-l) 0
  let z := max (-l) 0
  have hq : r-l ≤ q := le_max_left _ _
  have hq₀ : 0 ≤ q := le_max_right _ _
  have hz : -l ≤ z := le_max_left _ _
  have hz₀ : 0 ≤ z := le_max_right _ _
  have hzq : z ≤ q := max_le (by linarith) hq₀
  have hdiff : r - max l 0 ≤ q-z := by
    rcases le_total l 0 with h | h
    · simp only [max_eq_right h, z, max_eq_left (neg_nonneg.mpr h)]
      linarith
    · simp only [max_eq_left h, z, max_eq_right (neg_nonpos.mpr h)]
      linarith
  have bound (T L : ℝ) (hT : 0 ≤ T) (hT' : T ≤ 1)
      (hL : 0 ≤ L) (hL' : r + 4 * max l 0 ≤ 5*L) :
      (5/4)*max (r*T-L) 0 ≤ T*(q-z) := by
    rcases le_total (r*T-L) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      exact mul_nonneg hT (sub_nonneg.mpr hzq)
    · rw [max_eq_left h]
      have h₁ := mul_le_mul_of_nonneg_right hT' hL
      have h₂ := mul_le_mul_of_nonneg_left
        (show (5/4)*(r-L) ≤ q-z by linarith only [hL', hdiff]) hT
      nlinarith only [h₁,h₂]
  have h₁ := bound B m hB (by linarith) hm hm'
  have h₂ := bound C n hC (by linarith) hn hn'
  have h₃ : max (r*A-l) 0 ≤ A*q+(1-A)*z := by
    apply max_le
    · have hp := mul_le_mul_of_nonneg_left hq hA
      have hnz := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1-A by linarith)
      nlinarith only [hp,hnz]
    · exact add_nonneg (mul_nonneg hA hq₀)
        (mul_nonneg (by linarith) hz₀)
  change _ ≤ q
  calc
    _ ≤ A*q+(1-A)*z+B*(q-z)+C*(q-z) := by linarith only [h₁,h₂,h₃]
    _ = q := by rw [show C=1-A-B by linarith]; ring

open scoped NNReal ENNReal Topology

noncomputable def incidentRepairRadius (t : Fin 3 → ℝ) : ℝ :=
  max 0 (min (t 0) (min (t 1) (min (t 2) (((∑ i, t i) - 1) / 2))))

theorem incidentRepair_sum_branch (a b c r : ℝ)
    (h : (a + b + c - 1) / 2 ≤ r) :
    4/7 ≤ (1-a)^2 + (1-b)^2 + (1-c)^2 + r^2 := by
  nlinarith only [h, sq_nonneg (1-a-2/7), sq_nonneg (1-b-2/7),
    sq_nonneg (1-c-2/7), sq_nonneg (r-4/7)]

theorem incidentRepair_price (t : Fin 3 → ℝ) :
    (1/2 : ℝ) ≤ (∑ i, (1 - t i)^2) + (incidentRepairRadius t)^2 := by
  let r := incidentRepairRadius t
  let d := ((∑ i, t i) - 1) / 2
  have h : min (t 0) (min (t 1) (min (t 2) d)) ≤ r := le_max_right _ _
  have splitMin (a b : ℝ) (hab : min a b ≤ r) : a ≤ r ∨ b ≤ r := by
    rcases le_total a b with h' | h'
    · exact Or.inl ((min_eq_left h') ▸ hab)
    · exact Or.inr ((min_eq_right h') ▸ hab)
  have coord (a : ℝ) (ha : a ≤ r) : 1/2 ≤ (1-a)^2 + r^2 := by
    nlinarith only [ha, sq_nonneg (1-a-1/2), sq_nonneg (r-1/2)]
  change (1/2 : ℝ) ≤ (∑ i, (1 - t i)^2) + r^2
  rw [Fin.sum_univ_three]
  rcases splitMin _ _ h with h₀ | h₁₂
  · linarith only [coord _ h₀, sq_nonneg (1-t 1), sq_nonneg (1-t 2)]
  rcases splitMin _ _ h₁₂ with h₁ | h₂d
  · linarith only [coord _ h₁, sq_nonneg (1-t 0), sq_nonneg (1-t 2)]
  rcases splitMin _ _ h₂d with h₂ | hd
  · linarith only [coord _ h₂, sq_nonneg (1-t 0), sq_nonneg (1-t 1)]
  · have hd' : (t 0 + t 1 + t 2 - 1) / 2 ≤ r := by
      simpa only [d, Fin.sum_univ_three] using hd
    linarith only [incidentRepair_sum_branch _ _ _ _ hd']

theorem incidentRepair_allocation (t : Fin 3 → ℝ)
    (ht : ∀ i, t i ≤ 1) (hp : 0 < incidentRepairRadius t) :
    ∃ w : Fin 3 → ℝ,
      (∀ i, 0 ≤ w i ∧ w i ≤ t i - incidentRepairRadius t) ∧
      ∑ i, w i = 1 - incidentRepairRadius t := by
  let d := ((∑ i, t i) - 1) / 2
  let r := min (t 0) (min (t 1) (min (t 2) d))
  have hr : 0 < r := by
    by_contra! hn
    have hz : incidentRepairRadius t = 0 := max_eq_left hn
    linarith only [hp, hz]
  have he : incidentRepairRadius t = r := max_eq_right hr.le
  rw [he]
  have h₀ : r ≤ t 0 := min_le_left _ _
  have h' : r ≤ min (t 1) (min (t 2) d) := min_le_right _ _
  have h₁ := h'.trans (min_le_left _ _)
  have h'' := h'.trans (min_le_right _ _)
  have h₂ := h''.trans (min_le_left _ _)
  have hd : r ≤ (t 0 + t 1 + t 2 - 1) / 2 := by
    simpa only [d, Fin.sum_univ_three] using h''.trans (min_le_right _ _)
  let b := min (t 1 - r) (1 - t 0)
  have hb : 0 ≤ b := le_min (sub_nonneg.mpr h₁) (sub_nonneg.mpr (ht 0))
  refine ⟨![t 0 - r, b, 1 - t 0 - b], ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ t 0 - r ∧ t 0 - r ≤ t 0 - r
      exact ⟨sub_nonneg.mpr h₀, le_rfl⟩
    · change 0 ≤ b ∧ b ≤ t 1 - r
      exact ⟨hb, min_le_left _ _⟩
    · change 0 ≤ 1 - t 0 - b ∧ 1 - t 0 - b ≤ t 2 - r
      refine ⟨sub_nonneg.mpr (min_le_right _ _), ?_⟩
      dsimp only [b]
      rcases le_total (t 1 - r) (1 - t 0) with h | h
      · rw [min_eq_left h]
        linarith only [hd]
      · rw [min_eq_right h]
        linarith only [h₂]
  · rw [Fin.sum_univ_three]
    change t 0 - r + b + (1 - t 0 - b) = 1 - r
    ring

def incidentSimplex : Set (Fin 3 → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ (∑ j, p j) ≤ 1}

noncomputable def incidentScore (p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1 - (∑ j, p j) + p i

theorem incidentRepair_closed_copy (t : Fin 3 → ℝ) (ht : ∀ i, t i ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) (hsr : s < incidentRepairRadius t) :
    ∃ q : Fin 3 → ℝ, ∀ p ∈ incidentSimplex,
      q + s • p ∈ incidentSimplex ∧ ∀ i, incidentScore (q + s • p) i < t i := by
  let r := incidentRepairRadius t
  obtain ⟨w, hw, hwSum⟩ := incidentRepair_allocation t ht (hs.trans_lt hsr)
  let q : Fin 3 → ℝ := fun i => w i + (r - s) / 3
  have hq : ∑ j, q j = 1 - s := by
    dsimp only [q]
    rw [Finset.sum_add_distrib, hwSum]
    simp [r] <;> ring
  refine ⟨q, ?_⟩
  intro p hp
  have hp₀ := hp.1
  have hp₁ := hp.2
  have hsum : ∑ j, (q + s • p) j = 1 - s + s * ∑ j, p j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq]
  constructor
  · refine ⟨fun i => ?_, ?_⟩
    · change 0 ≤ w i + (r - s) / 3 + s * p i
      exact add_nonneg (add_nonneg (hw i).1 (div_nonneg (sub_nonneg.mpr hsr.le)
        (by norm_num))) (mul_nonneg hs (hp₀ i))
    · rw [hsum]
      linarith only [mul_le_mul_of_nonneg_left hp₁ hs]
  · intro i
    have hpi : p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ => hp₀ j) (Finset.mem_univ i)
    unfold incidentScore
    rw [hsum]
    change 1 - (1 - s + s * ∑ j, p j) + (w i + (r - s) / 3 + s * p i) < t i
    change s < r at hsr
    have hwi : w i ≤ t i - r := (hw i).2
    linarith only [hwi, hsr, mul_le_mul_of_nonneg_left hpi hs]

theorem incidentThreshold_closed_copy (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (p : Fin 3 → ℝ) (hp : p ∈ incidentSimplex) (i : Fin 3) :
    (1 - a) • p ∈ incidentSimplex ∧ a ≤ incidentScore ((1 - a) • p) i := by
  have h := sub_nonneg.mpr ha.2
  have hsum : ∑ j, ((1 - a) • p) j ≤ 1 - a := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp.2 h
  have hpos (j : Fin 3) : 0 ≤ ((1 - a) • p) j := mul_nonneg h (hp.1 j)
  refine ⟨⟨hpos, hsum.trans (by linarith only [ha.1])⟩, ?_⟩
  unfold incidentScore
  linarith only [hsum, hpos i]

theorem incident_lipschitz_area (L : ℝ≥0) (f : Space → Space)
    (hf : LipschitzWith L f) (B : Set Space) :
    Measure.euclideanHausdorffMeasure 2 (f '' B) ≤
      (L : ℝ≥0∞)^2 * Measure.euclideanHausdorffMeasure 2 B := by
  have h : Measure.hausdorffMeasure (2 : ℝ) (f '' B) ≤
      (L : ℝ≥0∞)^2 * Measure.hausdorffMeasure (2 : ℝ) B := by
    simpa using hf.hausdorffMeasure_image_le (d := (2 : ℝ)) (by norm_num) B
  unfold Measure.euclideanHausdorffMeasure
  simp only [smul_apply]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h zero_le
    _ = _ := mul_left_comm _ _ _

theorem incident_project_carrier (c : Cylinder) {x : Space} (hx : x ∈ c.carrier) :
    projection c.axis x ∈ c.base := by
  obtain ⟨b, hb, a, rfl⟩ := hx
  simpa [projection, inner_add_right, real_inner_smul_right, c.perpendicular b hb,
    real_inner_self_eq_norm_sq, c.unit_axis] using hb

theorem incident_project_copy (u o x : Space) (s : ℝ) :
    projection u (o + s • x) = projection u o + s • projection u x := by
  simp only [projection, inner_add_right, real_inner_smul_right, add_smul, mul_smul,
    smul_sub]
  abel

theorem incident_shadow_pullback (K : Set Space) (c : Cylinder) (o : Space)
    {s : ℝ} (hs : s ≠ 0) (h : ∀ x ∈ K, o + s • x ∈ c.carrier) :
    projection c.axis '' K ⊆
      (fun y : Space => s⁻¹ • (y - projection c.axis o)) '' c.base := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨projection c.axis (o + s • x), incident_project_carrier c (h x hx), ?_⟩
  simp [incident_project_copy, smul_smul, hs]

theorem incident_inverse_lip (s : ℝ) (o : Space) :
    LipschitzWith ‖s⁻¹‖₊ (fun y : Space => s⁻¹ • (y - o)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (s⁻¹ • (x - o)) (s⁻¹ • (y - o)) ≤ (‖s⁻¹‖₊ : ℝ) * dist x y
  rw [dist_eq_norm, ← smul_sub, show x - o - (y - o) = x - y by abel,
    norm_smul, dist_eq_norm]
  exact le_rfl

theorem incident_copy_price (K : Set Space) (c : Cylinder) (o : Space)
    {s : ℝ} (hs : 0 < s) (h : ∀ x ∈ K, o + s • x ∈ c.carrier) :
    s^2 * minShadowArea K ≤ area c.base := by
  let L : ℝ≥0 := ‖s⁻¹‖₊
  have hle : Measure.euclideanHausdorffMeasure 2 (projection c.axis '' K) ≤
      (L : ℝ≥0∞)^2 * Measure.euclideanHausdorffMeasure 2 c.base :=
    (measure_mono (incident_shadow_pullback K c o hs.ne' h)).trans
      (incident_lipschitz_area L _ (incident_inverse_lip s (projection c.axis o)) c.base)
  have htop : (L : ℝ≥0∞)^2 * Measure.euclideanHausdorffMeasure 2 c.base ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) c.finite_area
  have hreal := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top htop hle) htop).mpr hle
  have hLn : (L : ℝ≥0∞).toReal = s⁻¹ := by
    simp [L, Real.norm_eq_abs, abs_of_pos hs]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, hLn] at hreal
  have hreal' : shadowArea K c.axis ≤ (s⁻¹)^2 * area c.base := hreal
  have hmin : minShadowArea K ≤ shadowArea K c.axis := by
    apply csInf_le _ (show ∃ u : Space, ‖u‖ = 1 ∧ shadowArea K c.axis = shadowArea K u from
      ⟨c.axis, c.unit_axis, rfl⟩)
    exact ⟨0, by rintro a ⟨u, hu, rfl⟩; exact ENNReal.toReal_nonneg⟩
  calc
    s^2 * minShadowArea K ≤ s^2 * ((s⁻¹)^2 * area c.base) :=
      mul_le_mul_of_nonneg_left (hmin.trans hreal') (sq_nonneg s)
    _ = area c.base := by field_simp [hs.ne']

theorem incident_chart_price (D : Set (Fin 3 → ℝ)) (o : Space)
    (A : (Fin 3 → ℝ) →ₗ[ℝ] Space) (c : Cylinder) (q : Fin 3 → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ p ∈ D, o + A (q + s • p) ∈ c.carrier) :
    s^2 * minShadowArea ((fun p => o + A p) '' D) ≤ area c.base := by
  rcases hs.eq_or_lt with hz | hp
  · rw [← hz, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact ENNReal.toReal_nonneg
  apply incident_copy_price _ c (o + A q - s • o) hp
  rintro _ ⟨p, hD, rfl⟩
  have he : o + A q - s • o + s • (o + A p) = o + A (q + s • p) := by
    simp only [map_add, map_smul, smul_add]
    abel
  rw [he]
  exact h p hD

theorem incident_price_endpoint {M b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : ∀ s : ℝ, 0 < s → s < r → s^2 * M ≤ b) : r^2 * M ≤ b := by
  rcases hr.eq_or_lt with hz | hp
  · simpa [← hz] using hb
  · have hc : Continuous (fun s : ℝ => s^2 * M) := by fun_prop
    have ht : Filter.Tendsto (fun s : ℝ => s^2 * M) (𝓝[<] r) (𝓝 (r^2 * M)) :=
      (hc.tendsto r).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin (s := Iio r) (a := r),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with s hsr hs
    exact h s hs hsr

theorem incident_four_certificate (o : Space) (A : (Fin 3 → ℝ) →ₗ[ℝ] Space)
    (t : Fin 3 → ℝ) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (c : Fin 4 → Cylinder)
    (hT : ∀ (i : Fin 3) p, p ∈ incidentSimplex →
      (o + A p ∈ (c i.castSucc).carrier ↔ t i ≤ incidentScore p i))
    (hCov : Covers ((fun p => o + A p) '' incidentSimplex) c) :
    ((∑ i, (1 - t i)^2) + (incidentRepairRadius t)^2) *
      minShadowArea ((fun p => o + A p) '' incidentSimplex) ≤ totalArea c := by
  let K := (fun p => o + A p) '' incidentSimplex
  have hi (i : Fin 3) : (1 - t i)^2 * minShadowArea K ≤ area (c i.castSucc).base := by
    apply incident_chart_price incidentSimplex o A _ 0 (sub_nonneg.mpr (ht i).2)
    intro p hp
    rw [zero_add]
    obtain ⟨hd, hscore⟩ := incidentThreshold_closed_copy _ (ht i) p hp i
    exact (hT i _ hd).mpr hscore
  have hr : (incidentRepairRadius t)^2 * minShadowArea K ≤ area (c (Fin.last 3)).base := by
    apply incident_price_endpoint ENNReal.toReal_nonneg (le_max_left _ _)
    intro s hs hsr
    obtain ⟨q, hq⟩ := incidentRepair_closed_copy t (fun i => (ht i).2) s hs.le hsr
    apply incident_chart_price incidentSimplex o A _ q hs.le
    intro p hp
    obtain ⟨hd, hmiss⟩ := hq p hp
    let x := o + A (q + s • p)
    have hx : x ∈ K := ⟨q + s • p, hd, rfl⟩
    obtain ⟨j, hj⟩ := hCov x hx
    exact Fin.lastCases (motive := fun k : Fin 4 =>
      x ∈ (c k).carrier → x ∈ (c (Fin.last 3)).carrier)
      id (fun i hxi => ((not_le_of_gt (hmiss i)) ((hT i _ hd).mp hxi)).elim) j hj
  change _ * minShadowArea K ≤ totalArea c
  calc
    _ = (∑ i, (1 - t i)^2 * minShadowArea K) + (incidentRepairRadius t)^2 *
        minShadowArea K := by rw [add_mul, Finset.sum_mul]
    _ ≤ (∑ i : Fin 3, area (c i.castSucc).base) + area (c (Fin.last 3)).base :=
      add_le_add (Finset.sum_le_sum fun i _ => hi i) hr
    _ = totalArea c := (Fin.sum_univ_castSucc (fun j : Fin 4 => area (c j).base)).symm

theorem incident_four_half (o : Space) (A : (Fin 3 → ℝ) →ₗ[ℝ] Space)
    (t : Fin 3 → ℝ) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (c : Fin 4 → Cylinder)
    (hT : ∀ (i : Fin 3) p, p ∈ incidentSimplex →
      (o + A p ∈ (c i.castSucc).carrier ↔ t i ≤ incidentScore p i))
    (hCov : Covers ((fun p => o + A p) '' incidentSimplex) c) :
    minShadowArea ((fun p => o + A p) '' incidentSimplex) / 2 ≤ totalArea c := by
  let K := (fun p => o + A p) '' incidentSimplex
  have hM : 0 ≤ minShadowArea K := by
    unfold minShadowArea
    refine le_csInf ?_ ?_
    · exact ⟨shadowArea K (c 0).axis, (c 0).axis, (c 0).unit_axis, rfl⟩
    · rintro a ⟨u, hu, rfl⟩
      exact ENNReal.toReal_nonneg
  change minShadowArea K / 2 ≤ totalArea c
  calc
    _ = (1/2 : ℝ) * minShadowArea K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (incidentRepair_price t) hM
    _ ≤ totalArea c := incident_four_certificate o A t ht c hT hCov

theorem incident_three_fifths :
    (∑ _i : Fin 3, (1 - 3/5 : ℝ)^2) + (incidentRepairRadius (fun _ => 3/5))^2 = 16/25 := by
  norm_num [incidentRepairRadius, Fin.sum_univ_three, min_def, max_def]

theorem incidentRepair_copy_scale_le (t q : Fin 3 → ℝ) (s : ℝ)
    (h : ∀ p ∈ incidentSimplex, q + s • p ∈ incidentSimplex ∧
      ∀ i, incidentScore (q + s • p) i ≤ t i) :
    s ≤ incidentRepairRadius t := by
  have hz : (0 : Fin 3 → ℝ) ∈ incidentSimplex := ⟨by simp, by simp⟩
  have hq : q ∈ incidentSimplex ∧ ∀ i, incidentScore q i ≤ t i := by
    simpa using h 0 hz
  let e : Fin 3 → ℝ := ![1, 0, 0]
  have he₁ : ∑ i, e i = 1 := by norm_num [e, Fin.sum_univ_three]
  have he : e ∈ incidentSimplex := by
    refine ⟨?_, he₁.le⟩
    intro i
    fin_cases i <;> norm_num [e]
  have hsum : (∑ i, q i) + s ≤ 1 := by
    have H := (h e he).1.2
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, he₁, mul_one] using H
  have hscore (i : Fin 3) : 1 - (∑ j, q j) + q i ≤ t i := hq.2 i
  have hcoord (i : Fin 3) : s ≤ t i := by linarith only [hsum, hscore i, hq.1.1 i]
  have hlast : s ≤ ((∑ i, t i) - 1) / 2 := by
    have h₀ := hscore 0
    have h₁ := hscore 1
    have h₂ := hscore 2
    simp only [Fin.sum_univ_three] at hsum h₀ h₁ h₂ ⊢
    linarith only [hsum, h₀, h₁, h₂]
  exact (le_min (hcoord 0) (le_min (hcoord 1) (le_min (hcoord 2) hlast))).trans
    (le_max_right _ _)



end Problem
