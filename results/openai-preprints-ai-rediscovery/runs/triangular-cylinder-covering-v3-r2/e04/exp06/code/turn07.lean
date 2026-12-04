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

namespace MeshCertificate

open scoped ENNReal

private theorem proj_sub (v x y : Space) :
    projection v (x-y) = projection v x - projection v y := by
  simp only [projection, inner_sub_right, sub_smul]
  abel

private theorem proj_smul (v x : Space) (a : ℝ) :
    projection v (a • x) = a • projection v x := by
  simp [projection, real_inner_smul_right, smul_sub, smul_smul]

theorem proj_contract (v x : Space) (hv : ‖v‖ = 1) :
    ‖projection v x‖ ≤ ‖x‖ := by
  have hx : ‖projection v x‖^2 = ‖x‖^2 - (inner ℝ v x)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [projection, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x v, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
    ring
  nlinarith [sq_nonneg (inner ℝ v x), norm_nonneg x, norm_nonneg (projection v x)]

theorem transport_disk (u v x a : Space) (R δ ρ : ℝ)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (huv : ‖u-v‖ ≤ δ)
    (hx : ‖x‖ ≤ R) (ha : ‖projection u x-a‖ ≤ ρ) :
    ‖projection v x - projection v a‖ ≤ ρ + R*δ := by
  have hd : ‖projection v u‖ ≤ δ := by
    have H := proj_contract v (u-v) hv
    rw [proj_sub, show projection v v = 0 by simp [projection, hv], sub_zero] at H
    exact H.trans huv
  have hc : |inner ℝ u x| ≤ R := by
    have H := abs_real_inner_le_norm u x
    rw [hu, one_mul] at H
    exact H.trans hx
  have hid : projection v x - projection v a =
      projection v (projection u x-a) + (inner ℝ u x) • projection v u := by
    rw [proj_sub, show projection u x = x - (inner ℝ u x) • u from rfl,
      proj_sub, proj_smul]
    abel
  rw [hid]
  calc
    _ ≤ ‖projection v (projection u x-a)‖ + ‖(inner ℝ u x) • projection v u‖ :=
      norm_add_le _ _
    _ ≤ ρ + R*δ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add ((proj_contract _ _ hv).trans ha)
        (mul_le_mul hc hd (norm_nonneg _) ((abs_nonneg _).trans hc))

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure MeshView {ι : Type*} [Fintype ι] (x : ι → Space) (w : ι → ℝ≥0∞) (η : ℝ) where
  axis : Space
  unit_axis : ‖axis‖ = 1
  coord : Space → Plane
  short : ∀ a b, ‖coord a - coord b‖ ≤ ‖a-b‖
  n : ℕ
  cell : Fin n → Set Plane
  tag : ι → Fin n
  measurable : ∀ j, MeasurableSet (cell j)
  disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  diameter : ∀ j, ∀ b ∈ cell j, ∀ c ∈ cell j, ‖b-c‖ ≤ η
  located : ∀ i, coord (projection axis (x i)) ∈ cell (tag i)
  budget : ∀ j, (∑ i, if tag i = j then w i else 0) ≤ volume (cell j)

private theorem pixel_budget {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (s : Finset ι) (tag : ι → κ) (w : ι → ℝ≥0∞)
    (cell : κ → Set Plane) (D : Set Plane)
    (hm : ∀ j, MeasurableSet (cell j))
    (hd : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hcap : ∀ j, (∑ i, if tag i = j then w i else 0) ≤ volume (cell j))
    (hin : ∀ i ∈ s, cell (tag i) ⊆ D) :
    (∑ i ∈ s, w i) ≤ volume D := by
  classical
  let t := s.image tag
  have hdis : (↑t : Set κ).PairwiseDisjoint cell := by
    intro i _ j _ hij
    exact hd i j hij
  have hmeas : ∀ j ∈ t, MeasurableSet (cell j) := fun j _ => hm j
  calc
    (∑ i ∈ s, w i) = ∑ j ∈ t, ∑ i ∈ s, if tag i = j then w i else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have ht : tag i ∈ t := Finset.mem_image_of_mem tag hi
      simp [ht]
    _ ≤ ∑ j ∈ t, volume (cell j) := by
      apply Finset.sum_le_sum
      intro j _
      refine le_trans ?_ (hcap j)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => bot_le)
    _ = volume (⋃ j ∈ t, cell j) := (measure_biUnion_finset hdis hmeas).symm
    _ ≤ volume D := by
      apply measure_mono
      intro p hp
      obtain ⟨j, hj, hjp⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hin i hi hjp

theorem net_disk_cap {ι : Type*} [Fintype ι] (x : ι → Space) (w : ι → ℝ≥0∞)
    {R δ η ρ : ℝ} (hR : ∀ i, ‖x i‖ ≤ R) {d : ℕ} (V : Fin d → MeshView x w η)
    (hnet : ∀ u : Space, ‖u‖ = 1 → ∃ j, ‖u-(V j).axis‖ ≤ δ)
    (u : Space) (hu : ‖u‖=1) (p : Space) :
    (∑ i, if ‖projection u (x i)-p‖ ≤ ρ then w i else 0) ≤
      ENNReal.ofReal (ρ+(R*δ+η))^2 * ENNReal.ofReal Real.pi := by
  classical
  obtain ⟨j, hj⟩ := hnet u hu
  let v := V j
  let s := Finset.univ.filter (fun i => ‖projection u (x i)-p‖ ≤ ρ)
  let a := v.coord (projection v.axis p)
  let D := Metric.closedBall a (ρ+(R*δ+η))
  have hin (i : ι) (hi : i ∈ s) : v.cell (v.tag i) ⊆ D := by
    intro z hz
    have h₁ := v.diameter _ z hz _ (v.located i)
    have h₂ := (v.short (projection v.axis (x i)) (projection v.axis p)).trans
      (transport_disk u v.axis (x i) p R δ ρ v.unit_axis hu hj (hR i)
        (Finset.mem_filter.mp hi).2)
    have h₃ := norm_add_le (z-v.coord (projection v.axis (x i)))
      (v.coord (projection v.axis (x i))-v.coord (projection v.axis p))
    rw [sub_add_sub_cancel] at h₃
    change dist z (v.coord (projection v.axis p)) ≤ _
    rw [dist_eq_norm]
    linarith
  have h := pixel_budget s v.tag w v.cell D v.measurable v.disjoint v.budget hin
  simpa only [s, Finset.sum_filter, D, EuclideanSpace.volume_closedBall_fin_two] using h

theorem weighted_overlap {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (B : Set α) (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i))
    (w : ι → ℝ≥0∞) (H : ℝ≥0∞)
    (h : ∀ p, (∑ i, (A i).indicator (fun _ => w i) p) ≤ H) :
    (∑ i, w i * μ (B ∩ A i)) ≤ H * μ B := by
  classical
  let f (i : ι) := (A i).indicator (fun _ => w i)
  have hf (i : ι) : Measurable (f i) := measurable_const.indicator (hA i)
  have heq (i : ι) : (∫⁻ p, f i p ∂μ.restrict B) = w i * μ (B ∩ A i) := by
    simp [f, lintegral_indicator (hA i), Measure.restrict_apply (hA i), inter_comm]
  calc
    (∑ i, w i * μ (B ∩ A i)) = ∑ i, ∫⁻ p, f i p ∂μ.restrict B := by simp only [heq]
    _ = ∫⁻ p, ∑ i, f i p ∂μ.restrict B := by
      symm
      exact lintegral_finsetSum _ (fun i _ => hf i)
    _ ≤ ∫⁻ _, H ∂μ.restrict B := lintegral_mono h
    _ = H * μ B := by simp

def DiskKernel : Prop :=
  ∀ (y : Space) (t : ℝ), 0 < t → ∃ ν : Measure Space,
    1 ≤ ν (Metric.closedBall y t) ∧
    ∀ c : Cylinder, ENNReal.ofReal (Real.pi*t^2) * ν c.carrier ≤
      Measure.euclideanHausdorffMeasure 2 (c.base ∩ Metric.closedBall (projection c.axis y) t)

theorem shrink_ball {K : Set Space} (hK : Convex ℝ K) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hball : Metric.closedBall (0 : Space) r ⊆ K)
    {x : Space} (hx : x ∈ K) :
    Metric.closedBall ((r/(r+ρ)) • x) ((r/(r+ρ))*ρ) ⊆ K := by
  let a := r/(r+ρ)
  let b := ρ/(r+ρ)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a+b=1 := by dsimp [a,b]; rw [← add_div, div_self (by positivity)]
  have he : a*ρ = b*r := by dsimp [a,b]; ring
  intro z hz
  change dist z (a • x) ≤ a*ρ at hz
  rw [dist_eq_norm, he] at hz
  have hz' : b⁻¹ • (z-a • x) ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hb)]
    calc
      _ ≤ b⁻¹*(b*r) := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hb.le)
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  have H := hK hx hz' ha.le hb.le hab
  rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul] at H
  simpa only [add_sub_cancel] using H

theorem scaled_disk_iff {a ρ : ℝ} (ha : 0 < a) (u x p : Space) :
    p ∈ Metric.closedBall (projection u (a • x)) (a*ρ) ↔
      ‖projection u x-a⁻¹ • p‖ ≤ ρ := by
  have he := proj_smul u x a
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, he]
  have he' : a • projection u x-p = a • (projection u x-a⁻¹ • p) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [he', norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  exact ⟨fun h => le_of_not_gt (fun h' => (not_lt_of_ge h) (mul_lt_mul_of_pos_left h' ha)),
    fun h => mul_le_mul_of_nonneg_left h ha.le⟩

theorem smoothed_cover {ι : Type*} [Fintype ι] (kernel : DiskKernel)
    {K : Set Space} (hK : Convex ℝ K) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hball : Metric.closedBall (0 : Space) r ⊆ K)
    (x : ι → Space) (hx : ∀ i, x i ∈ K) (w : ι → ℝ≥0∞) (H : ℝ≥0∞)
    (hcap : ∀ u : Space, ‖u‖=1 → ∀ p : Space,
      (∑ i, if ‖projection u (x i)-p‖ ≤ ρ then w i else 0) ≤ H)
    {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c) :
    ENNReal.ofReal (Real.pi*((r/(r+ρ))*ρ)^2) * ∑ i, w i ≤
      H * ∑ j, Measure.euclideanHausdorffMeasure 2 (c j).base := by
  classical
  let a := r/(r+ρ)
  have ha : 0 < a := by dsimp [a]; positivity
  let t := a*ρ
  have ht : 0 < t := mul_pos ha hρ
  let Q := ENNReal.ofReal (Real.pi*t^2)
  let μ : Measure Space := Measure.euclideanHausdorffMeasure 2
  let D (j : Fin m) (i : ι) := Metric.closedBall (projection (c j).axis (a • x i)) t
  choose ν hm hk using fun i => kernel (a • x i) t ht
  have hone (i : ι) : 1 ≤ ∑ j, ν i (c j).carrier := by
    have incl : Metric.closedBall (a • x i) t ⊆ ⋃ j, (c j).carrier := by
      intro z hz
      exact Set.mem_iUnion.mpr (hc z (shrink_ball hK hr hρ hball (hx i) hz))
    exact (hm i).trans ((measure_mono incl).trans (measure_iUnion_fintype_le _ _))
  have hover (j : Fin m) (p : Space) :
      (∑ i, (D j i).indicator (fun _ => w i) p) ≤ H := by
    convert hcap (c j).axis (c j).unit_axis (a⁻¹ • p) using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Set.indicator_apply, D, t, scaled_disk_iff ha]
  change Q * ∑ i, w i ≤ H * ∑ j, μ (c j).base
  calc
    Q * ∑ i, w i = ∑ i, w i * (Q * 1) := by
      simp only [mul_one, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ ≤ ∑ i, w i * (Q * ∑ j, ν i (c j).carrier) := by
      exact Finset.sum_le_sum (fun i _ => by gcongr; exact hone i)
    _ = ∑ j, ∑ i, w i * (Q * ν i (c j).carrier) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ j, ∑ i, w i * μ ((c j).base ∩ D j i) := by
      gcongr with j hj i hi
      exact hk i (c j)
    _ ≤ ∑ j, H * μ (c j).base := Finset.sum_le_sum (fun j _ =>
      weighted_overlap μ (c j).base (D j) (fun _ => Metric.isClosed_closedBall.measurableSet)
        w H (hover j))
    _ = H * ∑ j, μ (c j).base := (Finset.mul_sum ..).symm

theorem optimal_loss (r e ρ : ℝ) (hr : 0 < r) (he : 0 < e) (hρ : 0 < ρ) :
    (1+Real.sqrt (e/r))^2 ≤ (1+ρ/r)*(1+e/ρ) := by
  let t := Real.sqrt (e/r)
  have ht : t^2 = e/r := Real.sq_sqrt (by positivity)
  have ht' : r*t^2 = e := by rw [ht]; field_simp
  change (1+t)^2 ≤ _
  rw [← ht']
  field_simp [hr.ne', hρ.ne']
  nlinarith [sq_nonneg (ρ-r*t)]

theorem corrected_mass (M r e : ℝ) (hr : 0 < r) (he : 0 < e) :
    let ρ := Real.sqrt (r*e)
    M * (r/(r+ρ))^2 * (ρ/(ρ+e))^2 = M/(1+Real.sqrt (e/r))^4 := by
  let t := Real.sqrt (e/r)
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos he hr)
  have ht' : r*t^2 = e := by
    dsimp [t]
    rw [Real.sq_sqrt (div_nonneg he.le hr.le)]
    field_simp
  have hs : Real.sqrt (r*e) = r*t := by
    rw [show r*e = (r*t)^2 by rw [← ht']; ring,
      Real.sqrt_sq (mul_nonneg hr.le ht.le)]
  change M * (r/(r+Real.sqrt (r*e)))^2 *
    (Real.sqrt (r*e)/(Real.sqrt (r*e)+e))^2 = M/(1+t)^4
  rw [hs, ← ht']
  field_simp

private theorem sum_ofReal {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ENNReal.ofReal (∑ i ∈ s, w i) = ∑ i ∈ s, ENNReal.ofReal (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, ENNReal.ofReal_add (hw j) (Finset.sum_nonneg
      (fun i (_ : i ∈ s) => hw i)), ih]

theorem mesh_cover_cost {ι : Type*} [Fintype ι] (kernel : DiskKernel)
    {K : Set Space} (hK : Convex ℝ K) {r R δ η : ℝ} (hr : 0 < r)
    (he : 0 < R*δ+η) (hball : Metric.closedBall (0 : Space) r ⊆ K)
    (x : ι → Space) (hx : ∀ i, x i ∈ K) (hR : ∀ i, ‖x i‖ ≤ R)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {d : ℕ} (V : Fin d → MeshView x (fun i => ENNReal.ofReal (w i)) η)
    (hnet : ∀ u : Space, ‖u‖ = 1 → ∃ j, ‖u-(V j).axis‖ ≤ δ)
    {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c) :
    (∑ i, w i) / (1+Real.sqrt ((R*δ+η)/r))^4 ≤ totalArea c := by
  let e := R*δ+η
  have he' : 0 < e := he
  let ρ := Real.sqrt (r*e)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (mul_pos hr he')
  have hpos : 0 ≤ ρ+e := (add_pos hρ he').le
  have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  have htot : 0 ≤ totalArea c :=
    Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hareas : ENNReal.ofReal (totalArea c) =
      ∑ j, Measure.euclideanHausdorffMeasure 2 (c j).base := by
    let A (j : Fin m) := Measure.euclideanHausdorffMeasure 2 (c j).base
    change ENNReal.ofReal (∑ j, (A j).toReal) = ∑ j, A j
    calc
      _ = ∑ j, ENNReal.ofReal (A j).toReal :=
        sum_ofReal Finset.univ (fun j : Fin m => (A j).toReal)
          (fun _ => ENNReal.toReal_nonneg)
      _ = ∑ j, A j := Finset.sum_congr rfl
        (fun j _ => ENNReal.ofReal_toReal (c j).finite_area)
  have hb : ENNReal.ofReal (Real.pi*((r/(r+ρ))*ρ)^2) * ENNReal.ofReal (∑ i, w i) ≤
      ENNReal.ofReal (ρ+e)^2 * ENNReal.ofReal Real.pi * ENNReal.ofReal (totalArea c) := by
    rw [sum_ofReal _ w hw, hareas]
    exact smoothed_cover kernel hK hr hρ hball x hx _ _
      (net_disk_cap x _ hR V hnet) c hc
  have hreal := ENNReal.toReal_mono (by finiteness) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hpos,
    ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.toReal_ofReal htot,
    ENNReal.toReal_ofReal hsum, ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (sq_nonneg _))]
    at hreal
  have hcst : ((r/(r+ρ))*ρ)^2 * (∑ i, w i) ≤ (ρ+e)^2 * totalArea c := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h Real.pi_pos
    linarith only [hh, hreal]
  calc
    _ = (∑ i, w i) * (r/(r+ρ))^2 * (ρ/(ρ+e))^2 := (corrected_mass _ _ _ hr he').symm
    _ = ((r/(r+ρ))*ρ)^2 * (∑ i, w i) / (ρ+e)^2 := by rw [div_pow ρ]; ring
    _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos (add_pos hρ he'))).mpr (by linarith only [hcst])

structure CenteredMesh (K : Set Space) where
  n : ℕ
  x : Fin n → Space
  hx : ∀ i, x i ∈ K
  R : ℝ
  δ : ℝ
  η : ℝ
  hR : ∀ i, ‖x i‖ ≤ R
  he : 0 < R*δ+η
  w : Fin n → ℝ
  hw : ∀ i, 0 ≤ w i
  d : ℕ
  views : Fin d → MeshView x (fun i => ENNReal.ofReal (w i)) η
  net : ∀ u : Space, ‖u‖ = 1 → ∃ j, ‖u-(views j).axis‖ ≤ δ

theorem half_of_approaching_meshes (kernel : DiskKernel)
    {K : Set Space} (hK : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : Space) r ⊆ K)
    (hmesh : ∀ t : ℝ, t < minShadowArea K / 2 → ∃ b : CenteredMesh K,
      t ≤ (∑ i, b.w i) / (1+Real.sqrt ((b.R*b.δ+b.η)/r))^4)
    {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c) :
    minShadowArea K / 2 ≤ totalArea c := by
  by_contra! h
  let t := (totalArea c + minShadowArea K / 2) / 2
  have ht : t < minShadowArea K / 2 := by dsimp [t]; linarith
  obtain ⟨b, hb⟩ := hmesh t ht
  have hbound := mesh_cover_cost kernel hK hr b.he hball b.x b.hx b.hR b.w b.hw
    b.views b.net c hc
  have ht' : t ≤ totalArea c := hb.trans hbound
  dsimp [t] at ht'
  linarith

end MeshCertificate



end Problem
