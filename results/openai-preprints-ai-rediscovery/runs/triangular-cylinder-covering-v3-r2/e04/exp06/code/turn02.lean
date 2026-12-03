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

theorem optimal_loss (r e ρ : ℝ) (hr : 0 < r) (he : 0 < e) (hρ : 0 < ρ) :
    (1 + Real.sqrt (e/r))^2 ≤ (1 + ρ/r) * (1 + e/ρ) := by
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

private theorem proj_sub (v x y : Space) :
    projection v (x-y) = projection v x - projection v y := by
  simp only [projection, inner_sub_right, sub_smul]
  abel

private theorem proj_smul (v x : Space) (a : ℝ) :
    projection v (a • x) = a • projection v x := by
  simp [projection, real_inner_smul_right, smul_sub, smul_smul]

private theorem proj_self (v : Space) (hv : ‖v‖ = 1) : projection v v = 0 := by
  simp [projection, hv]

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
    rw [proj_sub, proj_self v hv, sub_zero] at H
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

theorem shrink_support {K : Set Space} (hK : Convex ℝ K) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hball : Metric.closedBall (0 : Space) r ⊆ K)
    {x y : Space} (hx : x ∈ K) (hy : ‖y‖ ≤ ρ) :
    (r/(r+ρ)) • (x+y) ∈ K := by
  have hdiv : 0 ≤ r/ρ := by positivity
  have hz : (r/ρ) • y ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hdiv]
    calc
      _ ≤ (r/ρ)*ρ := mul_le_mul_of_nonneg_left hy hdiv
      _ = r := div_mul_cancel₀ _ hρ.ne'
  have hsum : r/(r+ρ) + ρ/(r+ρ) = 1 := by
    rw [← add_div, div_self (by positivity)]
  have H := hK hx hz (by positivity : 0 ≤ r/(r+ρ))
    (by positivity : 0 ≤ ρ/(r+ρ)) hsum
  rw [smul_smul, show ρ/(r+ρ)*(r/ρ) = r/(r+ρ) by field_simp, ← smul_add] at H
  exact H

open scoped ENNReal

theorem pixel_budget {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (s : Finset ι) (tag : ι → κ) (w : ι → ℝ≥0∞)
    (cell : κ → Set Space) (μ : Measure Space) (D : Set Space)
    (hm : ∀ j, MeasurableSet (cell j))
    (hd : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hcap : ∀ j, (∑ i, if tag i = j then w i else 0) ≤ μ (cell j))
    (hin : ∀ i ∈ s, cell (tag i) ⊆ D) :
    (∑ i ∈ s, w i) ≤ μ D := by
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
    _ ≤ ∑ j ∈ t, μ (cell j) := by
      apply Finset.sum_le_sum
      intro j _
      refine le_trans ?_ (hcap j)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => zero_le _)
    _ = μ (⋃ j ∈ t, cell j) := by
      symm
      exact?
    _ ≤ μ D := by
      apply measure_mono
      intro p hp
      obtain ⟨j, hj, hjp⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hin i hi hjp

theorem touched_pixel {ι κ : Type*} (x : ι → Space) (tag : ι → κ)
    (cell : κ → Set Space) (u v a : Space) (R δ η ρ : ℝ)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (huv : ‖u-v‖ ≤ δ)
    (hR : ∀ i, ‖x i‖ ≤ R)
    (hcell : ∀ i, projection v (x i) ∈ cell (tag i))
    (hdiam : ∀ j, ∀ b ∈ cell j, ∀ c ∈ cell j, ‖b-c‖ ≤ η)
    (hperp : ∀ j, ∀ b ∈ cell j, inner ℝ v b = 0)
    (i : ι) (hi : ‖projection u (x i)-a‖ ≤ ρ) :
    cell (tag i) ⊆ {p | inner ℝ v p = 0 ∧ ‖p-projection v a‖ ≤ ρ+(R*δ+η)} := by
  intro p hp
  refine ⟨hperp _ p hp, ?_⟩
  have h₁ := hdiam _ p hp _ (hcell i)
  have h₂ := transport_disk u v (x i) a R δ ρ hv hu huv (hR i) hi
  have h₃ := norm_add_le (p-projection v (x i)) (projection v (x i)-projection v a)
  rw [sub_add_sub_cancel] at h₃
  linarith

end MeshCertificate



end Problem
