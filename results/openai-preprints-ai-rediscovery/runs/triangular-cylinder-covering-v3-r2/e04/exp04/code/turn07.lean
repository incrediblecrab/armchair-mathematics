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

open scoped ENNReal

noncomputable def incidentCost (B : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ((fun q : ℝ × ℝ => (q.1, q.1 * q.2)) ⁻¹' B).indicator
    (fun q => ENNReal.ofReal q.1) p

theorem incidentCost_measurable {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Measurable (incidentCost B) := by
  apply Measurable.indicator
  · fun_prop
  · apply hB.preimage
    fun_prop

theorem incidentCost_integral {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ p, incidentCost B p) ≤ volume B := by
  rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (incidentCost_measurable hB).aemeasurable,
    Measure.prod_apply hB]
  apply lintegral_mono
  intro x
  let S := Prod.mk x ⁻¹' B
  have hS : MeasurableSet S := hB.preimage (by fun_prop)
  have he : (fun y : ℝ => incidentCost B (x,y)) =
      ((fun y : ℝ => x*y) ⁻¹' S).indicator (fun _ => ENNReal.ofReal x) := by
    funext y
    by_cases h : (x,x*y) ∈ B <;> simp [incidentCost, S, Set.indicator, h]
  change (∫⁻ y : ℝ, incidentCost B (x,y)) ≤ volume S
  rw [he, lintegral_indicator (hS.preimage (by fun_prop)), setLIntegral_const]
  by_cases hx : 0 < x
  · rw [Real.volume_preimage_mul_left (ne_of_gt hx), abs_of_pos (inv_pos.mpr hx),
      ← mul_assoc, ← ENNReal.ofReal_mul hx.le, mul_inv_cancel₀ (ne_of_gt hx)]
    simp
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_gt hx)]

theorem incidentCost_integral_swap {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ p : ℝ × ℝ, incidentCost B p.swap) ≤ volume B := by
  have he : (∫⁻ p : ℝ × ℝ, incidentCost B p.swap) = ∫⁻ p, incidentCost B p := by
    rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod_swap]
  rw [he]
  exact incidentCost_integral hB

theorem incidentSheet_height {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    max 0 (x+y-1) ≤ x*y ∧ x*y ≤ min x y := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  constructor
  · apply max_le (mul_nonneg hx0 hy0)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]
  · apply le_min
    · nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy1)]
    · nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hx1)]

def incidentLayers : Set (ℝ × (ℝ × ℝ)) :=
  {q | q.2.1 ∈ Icc q.1 1 ∧ q.2.2 ∈ Icc q.1 1}

theorem incidentLayers_measurable : MeasurableSet incidentLayers := by
  change MeasurableSet (({q : ℝ × (ℝ × ℝ) | q.1 ≤ q.2.1} ∩ {q | q.2.1 ≤ 1}) ∩
    ({q | q.1 ≤ q.2.2} ∩ {q | q.2.2 ≤ 1}))
  apply MeasurableSet.inter <;> apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop

noncomputable def incidentLevelMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) (1/2))

theorem incidentLayers_mass :
    (incidentLevelMeasure.prod volume) incidentLayers = ENNReal.ofReal (7/24:ℝ) := by
  rw [Measure.prod_apply incidentLayers_measurable]
  calc
    _ = ∫⁻ s : ℝ in Icc (0:ℝ) (1/2), ENNReal.ofReal ((1-s)^2) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Icc (0:ℝ) (1/2)) measurableSet_Icc] with s hs
      change volume ((Icc s 1) ×ˢ (Icc s 1)) = ENNReal.ofReal ((1-s)^2)
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, pow_two,
        ENNReal.ofReal_mul (by linarith [hs.2] : 0 ≤ 1-s)]
    _ = _ := by
      have hi : IntegrableOn (fun s : ℝ => (1-s)^2) (Icc (0:ℝ) (1/2)) :=
        (show Continuous (fun s : ℝ => (1-s)^2) by fun_prop).integrableOn_Icc
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (fun s => sq_nonneg (1-s))),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
      rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^2) 1, integral_pow]
      norm_num

theorem incidentGraph_area (X Y Z : Set (ℝ × ℝ))
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hZ : MeasurableSet Z)
    (cover : ∀ x y : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
      (x,x*y) ∈ X ∨ (y,x*y) ∈ Y ∨ (x,y) ∈ Z) :
    ENNReal.ofReal (7/24:ℝ) ≤ volume X + volume Y + ENNReal.ofReal (1/2:ℝ) * volume Z := by
  letI : SFinite incidentLevelMeasure := by unfold incidentLevelMeasure; infer_instance
  let F : ℝ × ℝ → ℝ≥0∞ := Z.indicator (fun _ => ENNReal.ofReal (1/2:ℝ))
  have hswap : Measurable (fun p : ℝ × ℝ => incidentCost Y p.swap) :=
    (incidentCost_measurable hY).comp (by fun_prop)
  have hsum : Measurable (fun p : ℝ × ℝ => incidentCost X p + incidentCost Y p.swap) :=
    (incidentCost_measurable hX).add hswap
  have hF : (∫⁻ p, F p) = ENNReal.ofReal (1/2:ℝ) * volume Z :=
    (lintegral_indicator hZ _).trans (setLIntegral_const _ _)
  rw [← incidentLayers_mass, Measure.prod_apply_symm incidentLayers_measurable]
  calc
    _ ≤ ∫⁻ p : ℝ × ℝ, incidentCost X p + incidentCost Y p.swap + F p := by
      apply lintegral_mono
      intro p
      let S := ((fun s : ℝ => (s,p)) ⁻¹' incidentLayers) ∩ Icc 0 (1/2)
      change volume.restrict (Icc (0:ℝ) (1/2)) ((fun s : ℝ => (s,p)) ⁻¹' incidentLayers) ≤ _
      rw [Measure.restrict_apply (incidentLayers_measurable.preimage (by fun_prop))]
      change volume S ≤ _
      have bound {t : ℝ} (ht : S ⊆ Icc 0 t) : volume S ≤ ENNReal.ofReal t :=
        (measure_mono ht).trans_eq (by simp [Real.volume_Icc])
      by_cases hn : S.Nonempty
      · obtain ⟨s, hs⟩ := hn
        have hx : p.1 ∈ Icc (0:ℝ) 1 := ⟨hs.2.1.trans hs.1.1.1, hs.1.1.2⟩
        have hy : p.2 ∈ Icc (0:ℝ) 1 := ⟨hs.2.1.trans hs.1.2.1, hs.1.2.2⟩
        rcases cover _ _ hx hy with hh | hh | hh
        · have hb := bound (t := p.1) (fun u hu => ⟨hu.2.1, hu.1.1.1⟩)
          have hc : volume S ≤ incidentCost X p := by
            simpa [incidentCost, Set.indicator, hh] using hb
          simpa using add_le_add (add_le_add hc (show 0 ≤ incidentCost Y p.swap from bot_le))
            (show 0 ≤ F p from bot_le)
        · have hb := bound (t := p.2) (fun u hu => ⟨hu.2.1, hu.1.2.1⟩)
          have hc : volume S ≤ incidentCost Y p.swap := by
            simpa [incidentCost, Set.indicator, mul_comm p.2 p.1, hh] using hb
          simpa using add_le_add (add_le_add (show 0 ≤ incidentCost X p from bot_le) hc)
            (show 0 ≤ F p from bot_le)
        · have hb := bound (t := 1/2) (fun u hu => hu.2)
          have hc : volume S ≤ F p := by simpa [F, Set.indicator, hh] using hb
          simpa using add_le_add (show 0 ≤ incidentCost X p + incidentCost Y p.swap from bot_le) hc
      · simp [Set.not_nonempty_iff_eq_empty.mp hn]
    _ = (∫⁻ p, incidentCost X p) + (∫⁻ p : ℝ × ℝ, incidentCost Y p.swap) + ∫⁻ p, F p := by
      rw [lintegral_add_left hsum F, lintegral_add_left (incidentCost_measurable hX)
        (fun p : ℝ × ℝ => incidentCost Y p.swap)]
    _ ≤ _ := add_le_add (add_le_add (incidentCost_integral hX) (incidentCost_integral_swap hY)) hF.le

theorem incidentSheet_area (X Y Z : Set (ℝ × ℝ))
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hZ : MeasurableSet Z)
    (cover : ∀ x y z : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
      max 0 (x+y-1) ≤ z → z ≤ min x y → (x,z) ∈ X ∨ (y,z) ∈ Y ∨ (x,y) ∈ Z) :
    ENNReal.ofReal (7/24:ℝ) ≤ volume X + volume Y + ENNReal.ofReal (1/2:ℝ) * volume Z := by
  apply incidentGraph_area X Y Z hX hY hZ
  intro x y hx hy
  exact cover x y (x*y) hx hy (incidentSheet_height hx hy).1 (incidentSheet_height hx hy).2

theorem incidentSheet_real_bound {a b c : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (h : ENNReal.ofReal (7/24:ℝ) ≤ a + b + ENNReal.ofReal (1/2:ℝ) * c) :
    (7/24:ℝ) ≤ a.toReal + b.toReal + c.toReal / 2 := by
  have hab := ENNReal.add_ne_top.mpr ⟨ha,hb⟩
  have hmc := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top : ENNReal.ofReal (1/2:ℝ) ≠ ⊤) hc
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hab,hmc⟩) h
  rw [ENNReal.toReal_add hab hmc, ENNReal.toReal_add ha hb, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 7/24)] at hh
  linarith

theorem incidentSheet_affine_cost (a b c d D u v w : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) (hD : 0 < D)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (huD : u ≤ D) (hvD : v ≤ D) (hwD : w ≤ 2*D)
    (h : 7/24 ≤ a + b + c/2) :
    7*d/(24*D) ≤ d/u*a + d/v*b + d/w*c := by
  calc
    7*d/(24*D) = d/D*(7/24) := by field_simp
    _ ≤ d/D*(a+b+c/2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = d/D*a + d/D*b + d/(2*D)*c := by field_simp
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd.le hu huD) ha)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd.le hv hvD) hb))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd.le hw hwD) hc)

theorem incidentSheet_mem_affine {K : Set Space} (hK : Convex ℝ K) {o a b c : Space}
    (ho : o ∈ K) (ha : o+a ∈ K) (hb : o+b ∈ K) (hc : o+a+b+c ∈ K)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    o + x • a + y • b + (x*y) • c ∈ K := by
  have h0 := hK ho ha (sub_nonneg.mpr hx.2) hx.1 (by ring : 1-x+x=1)
  have h1 := hK hb hc (sub_nonneg.mpr hx.2) hx.1 (by ring : 1-x+x=1)
  have hh := hK h0 h1 (sub_nonneg.mpr hy.2) hy.1 (by ring : 1-y+y=1)
  convert hh using 1 <;> module

theorem incidentSheet_transverse_preimage (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h0 : M 0 2 = 0) (h1 : M 1 2 = 0) (hm : M.det ≠ 0)
    (B : Set VoxelPlane) (hB : MeasurableSet B) :
    let N : Matrix (Fin 2) (Fin 2) ℝ := M.submatrix Fin.castSucc Fin.castSucc
    volume (N.toLin' ⁻¹' B) = ENNReal.ofReal (|M 2 2| / |M.det|) * volume B := by
  intro N
  have he : M.det = N.det * M 2 2 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_three]
    change _ = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * M 2 2
    rw [h0,h1]
    ring
  have hp : N.det * M 2 2 ≠ 0 := he ▸ hm
  obtain ⟨hn,hz⟩ := mul_ne_zero_iff.mp hp
  rw [voxel_preimage_volume N B hB hn]
  have hratio : |N.det⁻¹| = |M 2 2| / |M.det| := by
    rw [he, abs_inv, abs_mul]
    field_simp [abs_ne_zero.mpr hn, abs_ne_zero.mpr hz]
  rw [hratio]

theorem incidentPlane_isometry_area (f : EuclideanSpace ℝ (Fin 2) → Space)
    (hf : Isometry f) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure.euclideanHausdorffMeasure 2 (f '' S) = volume S := by
  rw [hf.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

theorem incidentTrimmed_mass :
    (1/8:ℝ)*(1-1/8)^2 + (∫ s : ℝ in (1/8:ℝ)..(1/2:ℝ), (1-s)^2) = 71/256 := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^2) 1, integral_pow]
  norm_num

private theorem incident_abs_product (k t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |k*t| ≤ |k| := by
  rw [abs_mul, abs_of_nonneg ht.1]
  simpa using mul_le_mul_of_nonneg_left ht.2 (abs_nonneg k)

theorem incidentTilt_edge {x y b c m : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : 1/8 ≤ y) (hm0 : 0 ≤ m) (hm : m ≤ y) (h : |b| + |c| ≤ 1/128) :
    (12/13:ℝ)*m*(1+|b|+2*|c|) ≤ y + b*x - c := by
  have hcost : 1+|b|+2*|c| ≤ 65/64 := by linarith [abs_nonneg b]
  have hw := mul_le_mul_of_nonneg_left hcost hm0
  have he : -(1/128:ℝ) ≤ b*x-c := by
    linarith [incident_abs_product b x hx, neg_abs_le (b*x), le_abs_self c]
  nlinarith only [hw, hm, hy, he]

theorem incidentTilt_vertical {x y a b m : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hm0 : 0 ≤ m) (hm : m ≤ 1/2) (h : |a| + |b| ≤ 1/128) :
    (12/13:ℝ)*m*(|a|+|b|+2) ≤ 1-a*y-b*x := by
  have hcost : |a|+|b|+2 ≤ 257/128 := by linarith
  have hw := mul_le_mul_of_nonneg_left hcost hm0
  have herr := (add_le_add ((le_abs_self (a*y)).trans (incident_abs_product a y hy))
    ((le_abs_self (b*x)).trans (incident_abs_product b x hx))).trans h
  nlinarith only [hw, hm, herr]

theorem incidentTilt_secant (x₀ y₀ x₁ y₁ a b c t : ℝ) (hx : x₁-x₀=t*a)
    (hy : y₁-y₀=t*b) (hz : x₁*y₁-x₀*y₀=t*c) :
    t*(c-a*((y₁+y₀)/2)-b*((x₁+x₀)/2))=0 := by
  calc
    _ = (x₁*y₁-x₀*y₀) - (x₁-x₀)*((y₁+y₀)/2) - (y₁-y₀)*((x₁+x₀)/2) := by
      rw [hx,hy,hz]
      ring
    _ = 0 := by ring

theorem incidentTilt_strict_margin :
    (1/4:ℝ) < 213/832 ∧ (12/13:ℝ)*(71/256) = 213/832 := by norm_num



end Problem
