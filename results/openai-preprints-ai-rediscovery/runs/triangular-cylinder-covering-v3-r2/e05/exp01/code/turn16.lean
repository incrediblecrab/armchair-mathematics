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

-- from e04/library/l00
open Set MeasureTheory
open scoped ENNReal

theorem latticeShift_fractional_packing
    {X L : Type*} [Fintype X] [Fintype L] [DecidableEq L]
    (hits : X → L → Prop) [DecidableRel hits]
    (selected : Finset L) (weight : X → ℕ) (cap : L → ℕ)
    (hcover : ∀ x, ∃ l ∈ selected, hits x l)
    (hcap : ∀ l ∈ selected, ∑ x : X, (if hits x l then weight x else 0) ≤ cap l) :
    ∑ x : X, weight x ≤ ∑ l ∈ selected, cap l := by
  calc
    _ ≤ ∑ x : X, ∑ l ∈ selected, (if hits x l then weight x else 0) := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨l, hl, hh⟩ := hcover x
      calc
        weight x = (if hits x l then weight x else 0) := (if_pos hh).symm
        _ ≤ _ := Finset.single_le_sum (f := fun l => if hits x l then weight x else 0)
          (fun _ _ => Nat.zero_le _) hl
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hcap

theorem latticeShift_periodized_count
    {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddGroup G] [Countable G] [AddAction G Y] [MeasurableConstVAdd G Y]
    {ν : Measure X} {μ : Measure Y} [VAddInvariantMeasure G Y μ]
    {F B : Set Y} (hF : IsAddFundamentalDomain G F μ) (hB : MeasurableSet B)
    {shift : X → Y} (hshift : MeasurePreserving shift ν (μ.restrict F)) :
    (∫⁻ x, ∑' g : G, B.indicator (fun _ => (1 : ℝ≥0∞)) (-g +ᵥ shift x) ∂ν) = μ B := by
  let f : Y → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hB
  have hm (g : G) : Measurable (fun y : Y => f (-g +ᵥ y)) := by
    apply hf.comp
    first | exact measurable_const_vadd (-g) | fun_prop
  have hsum : Measurable (fun y : Y => ∑' g : G, f (-g +ᵥ y)) := by
    first | exact Measurable.ennreal_tsum hm | exact Measurable.tsum hm | fun_prop
  calc
    _ = ∫⁻ y in F, ∑' g : G, f (-g +ᵥ y) ∂μ := hshift.lintegral_comp hsum
    _ = ∑' g : G, ∫⁻ y in F, f (-g +ᵥ y) ∂μ :=
      lintegral_tsum (fun g => (hm g).aemeasurable)
    _ = ∫⁻ y, f y ∂μ := (hF.lintegral_eq_tsum' f).symm
    _ = μ B := by simp [f, lintegral_indicator hB]

theorem latticeShift_n8_integer_cut (a b T : ℕ)
    (h : (T = 120 ∧ 11879999691 ≤ (99*a + 140*b)*1000000) ∨
         (T = 128 ∧ 639120885 ≤ (5*a + 7*b)*1000000) ∨
         (T = 128 ∧ 12671999680 ≤ (99*a + 140*b)*1000000) ∨
         (T = 136 ∧ 13463999668 ≤ (99*a + 140*b)*1000000) ∨
         (T = 98 ∧ 9701999780 ≤ (99*a + 140*b)*1000000)) :
    (T : ℝ) ≤ (a : ℝ) + Real.sqrt 2 * (b : ℝ) := by
  have hc : 99*T ≤ 99*a + 140*b := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> omega
  have hr : 99*(T : ℝ) ≤ 99*(a : ℝ) + 140*(b : ℝ) := by exact_mod_cast hc
  have hs : (140 / 99 : ℝ) ≤ Real.sqrt 2 := by
    first
    | exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    | by_contra! hh
      have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg 2) hh
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hb : (0 : ℝ) ≤ b := by positivity
  linarith only [hr, mul_le_mul_of_nonneg_right hs hb]

-- from e04/library/l01
open MeasureTheory Set
open scoped ENNReal

theorem trace_flat_moment (a : ℝ) (ha : 0 ≤ a) :
    (∫ x in Icc (-a) a, x^2) = 2*a^3/3 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a), integral_pow]
  norm_num
  <;> ring

theorem trace_penalty_bound (a : ℝ) (ha : 0 ≤ a)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hcap : ν ≤ volume)
    (hm : ν.real univ = 2*a) (h2 : Integrable (fun x : ℝ => x^2) ν) :
    2*a^3/3 + (∫ x, max (x^2-a^2) 0 ∂ν) ≤ ∫ x, x^2 ∂ν := by
  let I := Icc (-a) a
  let d : ℝ → ℝ := I.indicator (fun x => a^2-x^2)
  have hI : MeasurableSet I := measurableSet_Icc
  have hdint : Integrable d volume := by
    apply (integrable_indicator_iff hI).mpr
    exact (by fun_prop : Continuous (fun x : ℝ => a^2-x^2)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hd : ∀ x, d x = max (a^2-x^2) 0 := by
    intro x
    by_cases h : x ∈ I
    · have h' : -a ≤ x ∧ x ≤ a := h
      rw [show d x = a^2-x^2 from indicator_of_mem h _, max_eq_left]
      nlinarith [mul_nonneg (show 0 ≤ a+x by linarith) (show 0 ≤ a-x by linarith)]
    · rw [show d x = 0 from indicator_of_notMem h _, max_eq_right]
      change ¬ (-a ≤ x ∧ x ≤ a) at h
      rcases lt_or_ge x (-a) with h₁ | h₁
      · nlinarith [mul_nonneg (show 0 ≤ -x-a by linarith) (show 0 ≤ -x+a by linarith)]
      · have hx : a < x := lt_of_not_ge (fun hx => h ⟨h₁,hx⟩)
        nlinarith [mul_nonneg (show 0 ≤ x-a by linarith) (show 0 ≤ x+a by linarith)]
  have hv : (∫ x, d x) = 4*a^3/3 := by
    rw [show (∫ x, d x) = ∫ x in I, a^2-x^2 from integral_indicator hI]
    change (∫ x in Icc (-a) a, a^2-x^2) = _
    have hc : IntegrableOn (fun _ : ℝ => a^2) (Icc (-a) a) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hs : IntegrableOn (fun x : ℝ => x^2) (Icc (-a) a) volume :=
      (by fun_prop : Continuous (fun x : ℝ => x^2)).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_sub hc hs, trace_flat_moment a ha, integral_const, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ a - -a),
      smul_eq_mul]
    ring
  have hle : (∫ x, d x ∂ν) ≤ 4*a^3/3 := by
    rw [← hv]
    exact integral_mono_measure hcap
      (Filter.Eventually.of_forall fun x => (hd x).symm ▸ le_max_right _ _) hdint
  have hpen : (fun x : ℝ => max (x^2-a^2) 0) = fun x => (x^2-a^2) + d x := by
    funext x
    rw [hd]
    rcases le_total (x^2) (a^2) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have hsub : Integrable (fun x : ℝ => x^2-a^2) ν := h2.sub (integrable_const (a^2))
  rw [hpen, integral_add hsub (hdint.mono_measure hcap),
    integral_sub h2 (integrable_const (a^2)), integral_const, hm, smul_eq_mul]
  linarith

theorem trace_uniform_of_moment_le (a : ℝ) (ha : 0 ≤ a)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hcap : ν ≤ volume)
    (hm : ν.real univ = 2*a) (h2 : Integrable (fun x : ℝ => x^2) ν)
    (hsmall : (∫ x, x^2 ∂ν) ≤ 2*a^3/3) :
    ν = volume.restrict (Icc (-a) a) := by
  have hp := trace_penalty_bound a ha ν hcap hm h2
  have hz : (∫ x, max (x^2-a^2) 0 ∂ν) = 0 :=
    le_antisymm (by linarith only [hp, hsmall]) (integral_nonneg fun x => le_max_right _ _)
  have hi : Integrable (fun x : ℝ => max (x^2-a^2) 0) ν := by
    apply h2.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by nlinarith [sq_nonneg a]) (sq_nonneg x)
  have haz := (integral_eq_zero_iff_of_nonneg (fun x : ℝ => le_max_right (x^2-a^2) 0) hi).mp hz
  have hsupp : ∀ᵐ x ∂ν, x ∈ Icc (-a) a := by
    filter_upwards [haz] with x hx
    change max (x^2-a^2) 0 = 0 at hx
    have hs : x^2 ≤ a^2 := by linarith [le_max_left (x^2-a^2) 0]
    exact abs_le.mp (by simpa only [abs_of_nonneg ha] using (sq_le_sq.mp hs))
  apply Measure.eq_of_le_of_measure_univ_eq
  · calc
      ν = ν.restrict (Icc (-a) a) := (Measure.restrict_eq_self_of_ae_mem hsupp).symm
      _ ≤ _ := Measure.restrict_mono Subset.rfl hcap
  · rw [Measure.restrict_apply_univ, Real.volume_Icc, show a - -a = 2*a by ring, ← hm]
    exact (ENNReal.ofReal_toReal (measure_ne_top ν univ)).symm

theorem trace_all_marginals {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (a : ℝ) (ha : 0 ≤ a)
    (hm : μ.real univ = 2*a)
    (hcap : ∀ c s : ℝ, c^2+s^2=1 → μ.map (fun z => c*X z + s*Y z) ≤ volume)
    (hr : Integrable (fun z => X z ^ 2 + Y z ^ 2) μ)
    (hE : (∫ z, X z ^ 2 + Y z ^ 2 ∂μ) ≤ 4*a^3/3)
    (c s : ℝ) (hu : c^2+s^2=1) :
    μ.map (fun z => c*X z + s*Y z) = volume.restrict (Icc (-a) a) := by
  let F (p q : ℝ) (z : Ω) := p*X z + q*Y z
  have hF (p q : ℝ) : Measurable (F p q) :=
    (measurable_const.mul hX).add (measurable_const.mul hY)
  have rot (p q : ℝ) (h : p^2+q^2=1) (z : Ω) :
      (F p q z)^2 + (F (-q) p z)^2 = X z ^ 2 + Y z ^ 2 := by
    calc
      _ = (p^2+q^2)*(X z ^ 2 + Y z ^ 2) := by dsimp [F]; ring
      _ = _ := by rw [h, one_mul]
  have hi (p q : ℝ) (h : p^2+q^2=1) : Integrable (fun z => (F p q z)^2) μ := by
    apply hr.mono' (by dsimp [F]; fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    linarith only [rot p q h z, sq_nonneg (F (-q) p z)]
  have hj (p q : ℝ) (h : p^2+q^2=1) :
      Integrable (fun x : ℝ => x^2) (μ.map (F p q)) :=
    (integrable_map_measure (by fun_prop) (hF p q).aemeasurable).2 (hi p q h)
  have hm' (p q : ℝ) : (μ.map (F p q)).real univ = 2*a := by
    simpa [Measure.real, Measure.map_apply (hF p q)] using hm
  have he (p q : ℝ) :
      (∫ x, x^2 ∂μ.map (F p q)) = ∫ z, (F p q z)^2 ∂μ :=
    integral_map (hF p q).aemeasurable (by fun_prop)
  have hv : (-s)^2+c^2=1 := by nlinarith only [hu]
  have hp := trace_penalty_bound a ha (μ.map (F (-s) c)) (hcap _ _ hv)
    (hm' _ _) (hj _ _ hv)
  have hpos : 0 ≤ ∫ x, max (x^2-a^2) 0 ∂μ.map (F (-s) c) :=
    integral_nonneg fun _ => le_max_right _ _
  rw [he] at hp
  have hsum : (∫ z, (F c s z)^2 ∂μ) + (∫ z, (F (-s) c z)^2 ∂μ) ≤ 4*a^3/3 := by
    rw [← integral_add (hi _ _ hu) (hi _ _ hv)]
    simpa only [rot c s hu] using hE
  apply trace_uniform_of_moment_le a ha (μ.map (F c s)) (hcap _ _ hu) (hm' _ _) (hj _ _ hu)
  rw [he]
  linarith only [hsum, hp, hpos]

theorem trace_tomography {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ univ = ν univ)
    (h : ∀ u : E, ‖u‖ = 1 →
      μ.map (fun x => inner ℝ x u) = ν.map (fun x => inner ℝ x u)) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply]
  by_cases ht : t = 0
  · subst t
    simp [Measure.real, hm]
  let u := ‖t‖⁻¹ • t
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  let π₁ : E → ℝ := fun x => inner ℝ x u
  let f : ℝ → ℂ := fun y => Complex.exp ((↑(‖t‖ * y) : ℂ) * Complex.I)
  have he (x : E) : ‖t‖ * π₁ x = inner ℝ x t := by
    simp [π₁, u, inner_smul_right, hn]
  have hi (η : Measure E) : (∫ y, f y ∂η.map π₁) =
      ∫ x, Complex.exp ((↑(inner ℝ x t) : ℂ) * Complex.I) ∂η := by
    rw [integral_map (by dsimp [π₁]; fun_prop) (by dsimp [f]; fun_prop)]
    simp only [f, he]
  exact (hi μ).symm.trans ((congrArg (fun η : Measure ℝ => ∫ y, f y ∂η) (h u hu)).trans (hi ν))

-- from e04/library/l02
open MeasureTheory Set
open scoped ENNReal

theorem trace_disk_cap_bound (μ : Measure VoxelPlane) (a d q M : ℝ)
    (hd : 0 < d) (hd' : d ≤ 2*a) (hq : 0 ≤ q) (hqd : 2*a*d ≤ q^2)
    (hM : 0 ≤ M)
    (hdisk : ∀ᵐ z ∂μ, (z 0)^2 + (z 1)^2 ≤ a^2)
    (hx : μ.map (fun z : VoxelPlane => z 0) = volume.restrict (Icc (-a) a))
    (hdom : μ ≤ ENNReal.ofReal M • volume) :
    1 ≤ 2*M*q := by
  let L : VoxelPlane := ![a-d, -q]
  let U : VoxelPlane := ![a, q]
  let S := (fun z : VoxelPlane => z 0) ⁻¹' Icc (a-d) a
  have ha : 0 ≤ a := by linarith
  have hsub : Icc (a-d) a ⊆ Icc (-a) a := by
    intro x h
    exact ⟨by linarith [h.1], h.2⟩
  have hS : μ S = ENNReal.ofReal d := by
    calc
      μ S = (μ.map (fun z : VoxelPlane => z 0)) (Icc (a-d) a) :=
        (Measure.map_apply (by fun_prop : Measurable (fun z : VoxelPlane => z 0))
          measurableSet_Icc).symm
      _ = _ := by
        rw [hx, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
          Real.volume_Icc, show a - (a-d) = d by ring]
  have hle : μ S ≤ μ (Icc L U) := by
    apply measure_mono_ae
    filter_upwards [hdisk] with z hz
    intro hzS
    change a-d ≤ z 0 ∧ z 0 ≤ a at hzS
    have hy : (z 1)^2 ≤ q^2 := by
      nlinarith only [hz, hqd, sq_nonneg (z 0-a), mul_le_mul_of_nonneg_left hzS.1 ha]
    have hy' : -q ≤ z 1 ∧ z 1 ≤ q :=
      abs_le.mp (by simpa only [abs_of_nonneg hq] using sq_le_sq.mp hy)
    constructor
    · intro i
      fin_cases i
      · exact hzS.1
      · exact hy'.1
    · intro i
      fin_cases i
      · exact hzS.2
      · exact hy'.2
  have hvol : volume (Icc L U) = ENNReal.ofReal d * ENNReal.ofReal (2*q) := by
    simp [Real.volume_Icc_pi, Fin.prod_univ_two, L, U,
      show a - (a-d) = d by ring, show q - -q = 2*q by ring, two_mul]
  have H : ENNReal.ofReal d ≤ ENNReal.ofReal M * (ENNReal.ofReal d * ENNReal.ofReal (2*q)) := by
    calc
      ENNReal.ofReal d = μ S := hS.symm
      _ ≤ μ (Icc L U) := hle
      _ ≤ (ENNReal.ofReal M • (volume : Measure VoxelPlane)) (Icc L U) := hdom _
      _ = _ := by rw [Measure.smul_apply, smul_eq_mul, hvol]
  rw [← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul hM] at H
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal hd.le, ENNReal.toReal_ofReal (by positivity)] at hr
  by_contra! h
  nlinarith only [hr, mul_lt_mul_of_pos_right h hd]

theorem trace_no_bounded_disk_density (μ : Measure VoxelPlane) (a : ℝ) (ha : 0 < a)
    (hdisk : ∀ᵐ z ∂μ, (z 0)^2 + (z 1)^2 ≤ a^2)
    (hx : μ.map (fun z : VoxelPlane => z 0) = volume.restrict (Icc (-a) a))
    (M : ℝ) (hM : 0 ≤ M) :
    ¬ μ ≤ ENNReal.ofReal M • volume := by
  intro hdom
  let q : ℝ := 1/(4*(M+1))
  let d : ℝ := min a (q^2/(2*a))
  have hq : 0 < q := by dsimp [q]; positivity
  have hd : 0 < d := lt_min ha (by positivity)
  have hd' : d ≤ 2*a := (min_le_left _ _).trans (by linarith)
  have hqd : 2*a*d ≤ q^2 := by
    have h : d ≤ q^2/(2*a) := min_le_right _ _
    simpa only [mul_comm d] using (le_div_iff₀ (by positivity : 0 < 2*a)).mp h
  have H := trace_disk_cap_bound μ a d q M hd hd' hq.le hqd hM hdisk hx hdom
  have he : q*(4*(M+1)) = 1 := div_mul_cancel₀ _ (by positivity : 4*(M+1) ≠ 0)
  nlinarith only [he, H, hq]

-- from e04/library/l03
open MeasureTheory
open Filter Topology

theorem edgeTilt_second_test (F : ℝ → ℝ) (J D : ℝ)
    (sat : F 0 = J)
    (cap : ∀ t : ℝ, F t ≤ J / Real.sqrt (1+t^2))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hD : Tendsto (fun n => (F (t n) + F (-t n) - 2*F 0)/(t n)^2)
      atTop (𝓝 D)) : D ≤ -J := by
  let c (u : ℝ) := Real.sqrt (1+u^2)
  have hc (u : ℝ) : 0 < c u := by dsimp [c]; positivity
  have hc2 (u : ℝ) : (c u)^2 = 1+u^2 := Real.sq_sqrt (by positivity)
  have est (u : ℝ) (hu : 0 < u) :
      (F u + F (-u) - 2*F 0)/u^2 ≤ -2*J/(c u*(1+c u)) := by
    have hm : F (-u) ≤ J / c u := by simpa [c] using cap (-u)
    have hden : 0 < 1+c u := add_pos zero_lt_one (hc u)
    have hrat : 1-c u = -u^2/(1+c u) := by
      apply (eq_div_iff (ne_of_gt hden)).2
      nlinarith [hc2 u]
    calc
      _ ≤ (J/c u + J/c u - 2*J)/u^2 := by
        rw [sat]
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (add_le_add (cap u) hm) _) (sq_nonneg u)
      _ = (2*J*(1-c u))/(c u*u^2) := by
        field_simp [ne_of_gt (hc u), ne_of_gt hu] <;> ring
      _ = _ := by
        rw [hrat]
        field_simp [ne_of_gt (hc u), ne_of_gt hden, ne_of_gt hu]
  have hd : Continuous (fun u : ℝ => c u*(1+c u)) := by dsimp [c]; fun_prop
  have hn (u : ℝ) : c u*(1+c u) ≠ 0 :=
    (mul_pos (hc u) (add_pos zero_lt_one (hc u))).ne'
  have hcont : Continuous (fun u : ℝ => -2*J/(c u*(1+c u))) :=
    continuous_const.div hd hn
  have hle := le_of_tendsto_of_tendsto' hD ((hcont.tendsto 0).comp ht0)
    (fun n => est (t n) (ht n))
  change D ≤ -2*J/(c 0*(1+c 0)) at hle
  norm_num [c] at hle
  linarith

theorem edgeTilt_integrated_test {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℝ → α → ℝ) (J : ℝ) (t : ℕ → ℝ)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hf : ∀ u, Integrable (f u) μ)
    (sat : ∫ z, f 0 z ∂μ = J)
    (cap : ∀ u, ∫ z, f u z ∂μ ≤ J / Real.sqrt (1+u^2))
    (g bound : α → ℝ) (hb : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ z ∂μ,
      ‖(f (t n) z + f (-t n) z - 2*f 0 z)/(t n)^2‖ ≤ bound z)
    (hlim : ∀ᵐ z ∂μ, Tendsto
      (fun n => (f (t n) z + f (-t n) z - 2*f 0 z)/(t n)^2) atTop (𝓝 (g z))) :
    ∫ z, g z ∂μ ≤ -J := by
  let Q (n : ℕ) (z : α) := (f (t n) z + f (-t n) z - 2*f 0 z)/(t n)^2
  have hi (n : ℕ) : Integrable (Q n) μ :=
    (((hf (t n)).add (hf (-t n))).sub ((hf 0).const_mul 2)).div_const _
  have hh : Tendsto (fun n => ∫ z, Q n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) :=
    tendsto_integral_of_dominated_convergence bound (fun n => (hi n).aestronglyMeasurable)
      hb hbound hlim
  apply edgeTilt_second_test (fun u => ∫ z, f u z ∂μ) J _ sat cap t ht ht0
  have he (n : ℕ) : (∫ z, Q n z ∂μ) =
      ((∫ z, f (t n) z ∂μ) + (∫ z, f (-t n) z ∂μ) - 2*(∫ z, f 0 z ∂μ))/(t n)^2 := by
    have ha : Integrable (fun z => f (t n) z + f (-t n) z) μ :=
      (hf (t n)).add (hf (-t n))
    have hb' : Integrable (fun z => 2*f 0 z) μ := (hf 0).const_mul 2
    have h₁ : (∫ z, (f (t n) z + f (-t n) z) - 2*f 0 z ∂μ) =
        (∫ z, f (t n) z + f (-t n) z ∂μ) - (∫ z, 2*f 0 z ∂μ) :=
      integral_sub ha hb'
    have h₂ : (∫ z, f (t n) z + f (-t n) z ∂μ) =
        (∫ z, f (t n) z ∂μ) + (∫ z, f (-t n) z ∂μ) := integral_add (hf _) (hf _)
    have h₃ : (∫ z, 2*f 0 z ∂μ) = 2*(∫ z, f 0 z ∂μ) := integral_const_mul _ _
    simp only [Q, integral_div, h₁, h₂, h₃]
  simpa only [he] using hh

-- from e04/library/l04
namespace RepairDual

def edgeRows : List (List ℤ) :=
  [[16,8,24,-6,-78,-58,-45,-34,-16,-6,-16,-16,-16],
   [0,6,-4,-44,-13,0,0,10,0,0,0],
   [32,30,1,-16,-32,-22,-32,-32,-32],
   [57,28,-18,0,8,8,8],
   [78,132,130,148,172],
   [166,174,210],
   [278]]

def edgeNode (i j : ℕ) : ℤ :=
  (edgeRows.getD (min i j) []).getD (max i j - min i j) 0

def midNode (i j : ℕ) : ℤ :=
  if i = 5 ∧ j = 5 then 42
  else if min i j = 5 ∧ max i j = 6 then 66
  else if i = 6 ∧ j = 6 then 114 else 0

def interp (mainDiag : Bool) (node : ℕ → ℕ → ℤ) (q x y : ℕ) : ℤ :=
  let i := x / q
  let j := y / q
  let f := x % q
  let g := y % q
  let t := if mainDiag then min f g else f + g - q
  ((q + t - f - g : ℕ) : ℤ) * node i j +
    ((f - t : ℕ) : ℤ) * node (i+1) j +
    ((g - t : ℕ) : ℤ) * node i (j+1) +
    (t : ℤ) * node (i+1) (j+1)

def edgeSum (q a b c d : ℕ) : ℤ :=
  let e := interp false edgeNode q
  e a b + e a c + e a d + e b c + e b d + e c d

def midSum (q a b c d : ℕ) : ℤ :=
  let fold := fun t : ℕ => min t (12*q-t)
  let x := fold (a+b)
  let y := fold (a+c)
  let z := fold (a+d)
  let m := interp true midNode q
  m x y + m x z + m y z

def gridCheck (q : ℕ) : Bool :=
  let n := 12*q
  (List.range (n/4+1)).all fun a =>
    (List.range (n/3+1)).all fun b =>
      (List.range (n/2+1)).all fun c =>
        if a ≤ b ∧ b ≤ c ∧ a+b+c+c ≤ n then
          decide (edgeSum q a b c (n-a-b-c) ≤ midSum q a b c (n-a-b-c))
        else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : gridCheck 3 = true ∧ gridCheck 4 = true := by decide

theorem vertex_bound (q a b c d : ℕ) (hq : q = 3 ∨ q = 4)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hs : a+b+c+d = 12*q) :
    edgeSum q a b c d ≤ midSum q a b c d := by
  have h : gridCheck q = true := by
    rcases hq with rfl | rfl
    · exact checked.1
    · exact checked.2
  simp only [gridCheck, List.all_eq_true, List.mem_range] at h
  have hv := h a (by omega) b (by omega) c (by omega)
  have hc : a+b+c+c ≤ 12*q := by omega
  have hd : 12*q-a-b-c = d := by omega
  simpa [hab, hbc, hc, hd] using hv

def triangleProduct (a b c x y z : ℤ) : ℤ :=
  (a+b+c)*(x+y+z) + a*x+b*y+c*z

def edgeIntegral : ℤ :=
  ((List.range 12).map fun i =>
    ((List.range (12-i)).map fun j =>
      let ell := fun x y : ℕ =>
        let l := 12-x-y
        ((l + (if max i j < 6 then min l (x+y) else 0) : ℕ) : ℤ)
      let e := edgeNode
      triangleProduct (e i j) (e (i+1) j) (e i (j+1))
        (ell i j) (ell (i+1) j) (ell i (j+1)) +
      (if i+j < 11 then
        triangleProduct (e (i+1) (j+1)) (e (i+1) j) (e i (j+1))
          (ell (i+1) (j+1)) (ell (i+1) j) (ell i (j+1))
       else 0)).sum).sum

def midIntegral : ℤ :=
  ((List.range 6).map fun i =>
    ((List.range 6).map fun j =>
      4 * (2*midNode i j + midNode (i+1) j + midNode i (j+1) +
        2*midNode (i+1) (j+1))).sum).sum

theorem separator_integrals : edgeIntegral = 60660 ∧ midIntegral = 3504 := by decide

theorem separator_strict : 1 / Real.sqrt 2 < (1685 / 2336 : ℝ) := by
  have hp := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  rw [div_lt_iff₀ hp]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    mul_self_nonneg (Real.sqrt 2 - 2336/1685),
    mul_pos hp (by norm_num : (0 : ℝ) < 1)]

end RepairDual

namespace RepairArrangement

abbrev ZVec := Fin 3 → ℤ
abbrev RVec := Fin 3 → ℝ

def normals : List ZVec :=
  [![1,0,0], ![0,1,0], ![0,0,1], ![-1,-1,-1],
   ![1,1,0], ![1,-1,0], ![1,0,1], ![1,0,-1],
   ![0,-1,-1], ![2,1,1], ![0,1,1], ![0,1,-1],
   ![-1,0,-1], ![1,2,1], ![-1,-1,0], ![1,1,2]]

def crossI (a b : ZVec) : ZVec :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def detI (a b c : ZVec) : ℤ :=
  a 0 * crossI b c 0 + a 1 * crossI b c 1 + a 2 * crossI b c 2

def evalN (a : ZVec) (x : RVec) : ℝ :=
  (a 0 : ℝ)*x 0 + (a 1 : ℝ)*x 1 + (a 2 : ℝ)*x 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem detCheck :
    (normals.all fun a => normals.all fun b => normals.all fun c =>
      decide (detI a b c = 0 ∨ detI a b c ∣ (3 : ℤ) ∨
        detI a b c ∣ (4 : ℤ))) = true := by decide

private theorem adjIdentity (a b c : ZVec) (x : RVec) (i : Fin 3) :
    (detI a b c : ℝ) * x i =
      (crossI b c i : ℝ) * evalN a x +
      (crossI c a i : ℝ) * evalN b x +
      (crossI a b i : ℝ) * evalN c x := by
  fin_cases i <;> simp [detI, crossI, evalN] <;> ring

theorem simplex_vertex_grid (a b c : ZVec) (ha : a ∈ normals)
    (hb : b ∈ normals) (hc : c ∈ normals) (hd : detI a b c ≠ 0)
    (x : RVec) (w : ℝ) (hs : x 0 + x 1 + x 2 + w = 12)
    (A B C : ℤ) (hA : evalN a x = A) (hB : evalN b x = B)
    (hC : evalN c x = C) :
    ∃ q : ℤ, (q = 3 ∨ q = 4) ∧
      (∀ i, ∃ z : ℤ, (q : ℝ) * x i = z) ∧
      ∃ z : ℤ, (q : ℝ) * w = z := by
  have ht := detCheck
  simp only [List.all_eq_true, decide_eq_true_eq] at ht
  have hdiv : ∃ q : ℤ, (q = 3 ∨ q = 4) ∧ detI a b c ∣ q := by
    rcases ht a ha b hb c hc with h | h | h
    · exact (hd h).elim
    · exact ⟨3, Or.inl rfl, h⟩
    · exact ⟨4, Or.inr rfl, h⟩
  obtain ⟨q, hq, k, hk⟩ := hdiv
  have hk' : (q : ℝ) = (detI a b c : ℝ) * k := by exact_mod_cast hk
  have whole (i : Fin 3) : ∃ z : ℤ, (q : ℝ) * x i = z := by
    refine ⟨k * (crossI b c i * A + crossI c a i * B + crossI a b i * C), ?_⟩
    calc
      (q : ℝ) * x i = (k : ℝ) * ((detI a b c : ℝ) * x i) := by rw [hk']; ring
      _ = _ := by rw [adjIdentity, hA, hB, hC] <;> push_cast <;> ring
  obtain ⟨n₀,h₀⟩ := whole 0
  obtain ⟨n₁,h₁⟩ := whole 1
  obtain ⟨n₂,h₂⟩ := whole 2
  refine ⟨q, hq, whole, 12*q-n₀-n₁-n₂, ?_⟩
  push_cast
  linear_combination (q : ℝ) * hs - h₀ - h₁ - h₂

end RepairArrangement

namespace AffineLineCert

abbrev Point := List ℕ
abbrev Line := Fin 13 × ℕ
abbrev Entry := ℕ × ℕ

def charge (xs : List Entry) (k : ℕ) : ℕ :=
  (xs.map fun p => if p.1 = k then p.2 else 0).sum

private theorem charge_le (xs : List Entry) (k : ℕ) :
    charge xs k ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [charge]
  | cons p xs ih =>
    change (if p.1 = k then p.2 else 0) + charge xs k ≤ p.2 + _
    exact Nat.add_le_add (by split <;> simp) ih

private theorem charge_filter (xs : List Entry) (k : ℕ) (b : ℕ → Bool) (hb : b k = true) :
    charge (xs.filter fun p => b p.1) k = charge xs k := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases h : b p.1 = true
    · simp [h, charge] at ih ⊢
      exact ih
    · have hne : p.1 ≠ k := fun he => h (he ▸ hb)
      simp [h, hne, charge] at ih ⊢
      exact ih

def tree (cap : ℕ) : ℕ → ℕ → ℕ → List Entry → Bool
  | 0, _, _, xs => decide ((xs.map Prod.snd).sum ≤ cap)
  | d+1, lo, width, xs =>
    if (xs.map Prod.snd).sum ≤ cap then true else
      let m := lo + width / 2
      tree cap d lo (width / 2) (xs.filter fun p => decide (p.1 < m)) &&
        tree cap d m (width / 2) (xs.filter fun p => decide (m ≤ p.1))

theorem tree_sound (cap depth lo width : ℕ) (xs : List Entry) (k : ℕ)
    (h : tree cap depth lo width xs = true) : charge xs k ≤ cap := by
  induction depth generalizing lo width xs with
  | zero =>
    exact (charge_le xs k).trans (of_decide_eq_true h)
  | succ d ih =>
    by_cases hc : (xs.map Prod.snd).sum ≤ cap
    · exact (charge_le xs k).trans hc
    · simp only [tree, if_neg hc, Bool.and_eq_true] at h
      by_cases hk : k < lo + width / 2
      · have ht := ih _ _ _ h.1
        exact (charge_filter xs k (fun j : ℕ => decide (j < lo + width / 2))
          (decide_eq_true hk)).symm.le.trans ht
      · have ht := ih _ _ _ h.2
        exact (charge_filter xs k (fun j : ℕ => decide (lo + width / 2 ≤ j))
          (decide_eq_true (Nat.le_of_not_gt hk))).symm.le.trans ht

theorem cover_sum {α β : Type*} (S : List (α × ℕ)) (L : Finset β)
    (hits : β → α → Prop) [DecidableRel hits]
    (h : ∀ p ∈ S, ∃ l ∈ L, hits l p.1) :
    (S.map Prod.snd).sum ≤ ∑ l ∈ L,
      (S.map fun p => if hits l p.1 then p.2 else 0).sum := by
  induction S with
  | nil => simp
  | cons p S ih =>
    obtain ⟨l,hl,hp⟩ := h p (by simp)
    have hsingle : p.2 ≤ ∑ j ∈ L, (if hits j p.1 then p.2 else 0) := by
      calc
        p.2 = (if hits l p.1 then p.2 else 0) := (if_pos hp).symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => if hits j p.1 then p.2 else 0)
          (fun _ _ => Nat.zero_le _) hl
    have ht := ih (fun q hq => h q (by simp [hq]))
    simpa only [List.map_cons, List.sum_cons, Finset.sum_add_distrib] using
      Nat.add_le_add hsingle ht

def chart (N : ℕ) (i : Fin 13) (p : Point) : ℕ :=
  let a := p.getD 0 0
  let b := p.getD 1 0
  let c := p.getD 2 0
  let d := p.getD 3 0
  let enc := fun x y : ℕ => (2*N+1)*x+y
  match i.val with
  | 0 => enc c d
  | 1 => enc b d
  | 2 => enc b c
  | 3 => enc a d
  | 4 => enc a c
  | 5 => enc a b
  | 6 => enc (N+a-b) (N+c-d)
  | 7 => enc (N+a-c) (N+b-d)
  | 8 => enc (N+a-d) (N+b-c)
  | 9 => enc (N+b-d) (N+c-d)
  | 10 => enc (N+a-d) (N+c-d)
  | 11 => enc (N+a-d) (N+b-d)
  | _ => enc (N+a-c) (N+b-c)

def reps (N : ℕ) : List Point :=
  (List.range (N+1)).flatMap fun a =>
    (List.range (N-a+1)).flatMap fun b =>
      (List.range (N-a-b+1)).filterMap fun c =>
        let d := N-a-b-c
        if a ≤ b ∧ b ≤ c ∧ c ≤ d then some [a,b,c,d] else none

def choices : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | a :: xs => (a,xs) :: (((choices xs).filter fun p => p.1 != a).map
      fun p => (p.1, a :: p.2))

def perms : ℕ → List ℕ → List Point
  | 0, _ => [[]]
  | n+1, xs => (choices xs).flatMap fun p => (perms n p.2).map (p.1 :: ·)

def sample (N : ℕ) (weights : List ℕ) : List (Point × ℕ) :=
  ((reps N).zip weights).flatMap fun (p,w) =>
    if w = 0 then [] else (perms 4 p).map fun q => (q,w)

def capFor (e m f : ℕ) (i : Fin 13) : ℕ :=
  if i.val < 6 then e else if i.val < 9 then m else f

def check (N e m f mass : ℕ) (weights : List ℕ) : Bool :=
  let S := sample N weights
  S.all (fun p => decide (p.1.length = 4 ∧ p.1.sum = N)) &&
    decide ((S.map Prod.snd).sum = mass) &&
    (List.finRange 13).all (fun i => tree (capFor e m f i) 11 0 2048
      (S.map fun p => (chart N i p.1,p.2)))

theorem certified_cut (N e m f mass : ℕ) (weights : List ℕ)
    (hc : check N e m f mass weights = true) (L : Finset Line)
    (h : ∀ p : Point, p.length = 4 → p.sum = N →
      ∃ l ∈ L, chart N l.1 p = l.2) :
    mass ≤ ∑ l ∈ L, capFor e m f l.1 := by
  let S := sample N weights
  change (S.all _ && decide ((S.map Prod.snd).sum = mass) &&
    (List.finRange 13).all _) = true at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hs,hm⟩,hcols⟩ := hc
  rw [← hm]
  apply (cover_sum S L (fun l p => chart N l.1 p = l.2) ?_).trans
  · apply Finset.sum_le_sum
    intro l _
    have hc' := tree_sound _ _ _ _ _ l.2 (hcols l.1 (by simp))
    simpa [charge, List.map_map, Function.comp_def] using hc'
  · intro p hp
    exact h p.1 (hs p hp).1 (hs p hp).2

private def w19 : List ℕ :=
  [0,0,0,0,0,0,262,8873,5865,0,1309,0,3043,3522,0,1584,667,2585,4582,0,
   681,0,2501,5916,1874,4028,2354,248,989,5643,1586,911,3127,4898,1596,1610,
   6417,0,390,0,7677,1360,0,0,0,394,4261,0,2349,0,0,1400,3774,3576,5083,
   1415,1795,2987,2939,2820,2785,3903,2564,862,3895,2814,1860,0,2543,4112,
   2205,0,3791,3396,4044,2207,1041,2177,4318,1057,1468,4230,2801,0,902,
   3496,3437,2146,4980,1770,340,2463,161,0]

private def w20a : List ℕ :=
  [2494,5293,1462,0,0,0,0,2434,3317,0,0,6256,120,0,0,0,0,0,2763,569,0,0,
   0,529,3222,4557,1867,6488,0,1229,2043,3258,5651,2818,945,4421,4294,2358,
   3505,5240,2767,0,1459,0,0,0,0,0,0,412,3385,3095,3705,0,0,0,2199,4968,
   3658,4055,837,4347,2983,2859,3120,1709,1801,4820,1704,2328,3694,1050,
   507,4007,0,0,5721,4512,1491,983,4585,4746,963,4572,1958,2761,4384,1515,
   1718,1397,29,1643,0,2895,1919,0,4604,0,1114,3108,2321,2294,0,4913,1135,
   1416,0,0]

private def w20b : List ℕ :=
  [1554520,1104002,0,0,0,0,0,939467,569334,832677,0,2289158,836029,0,0,0,
   131144,0,636393,3273,0,373033,726208,138921,433757,1055461,350148,2172886,
   646560,302716,61756,1127413,1862431,626091,148076,875709,1791884,284314,
   1742185,1984528,1080759,858327,435043,0,0,0,0,0,313872,186905,1147019,
   559866,1006359,0,0,0,0,1104534,1385282,1674154,0,1597378,1040182,1024658,
   1082031,511502,862069,1289562,678875,572115,1110617,1045969,399596,827913,
   0,417667,1394632,1475394,1049637,0,1325342,1034502,121832,1470060,709725,
   873182,1430078,443234,594768,578496,364813,1107579,0,1129033,642851,0,
   1507737,78634,223268,1481489,630466,946513,0,1218886,554496,1126251,355510,0]

private def w21 : List ℕ :=
  [0,0,0,12,0,0,0,0,837,650,0,160,0,337,102,0,201,136,137,335,183,0,0,27,
   232,307,463,274,198,0,384,0,159,305,252,101,166,91,156,573,0,860,294,
   24,0,384,0,0,686,487,0,0,0,0,0,76,92,0,0,0,0,0,292,502,439,0,234,270,
   408,146,105,0,318,365,243,477,423,286,203,0,480,363,0,175,328,174,120,
   340,463,71,292,382,245,93,586,298,278,66,0,226,247,133,91,151,198,0,
   597,0,316,345,0,217,206,0,60,429,259,0,98,0]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked19 : check 19 30002 21001 12001 3299988 w19 = true := by decide +kernel
private theorem checked20a : check 20 30003 19414 12354 3608328 w20a = true := by decide +kernel
private theorem checked20b :
    check 20 10000002 7073172 3902440 1209523908 w20b = true := by decide +kernel
private theorem checked21 : check 21 3002 2101 1201 396036 w21 = true := by decide +kernel

private theorem priceSum (L : Finset Line) (e m f : ℕ) :
    (∑ l ∈ L, capFor e m f l.1) =
      e * (∑ l ∈ L, capFor 1 0 0 l.1) + m * (∑ l ∈ L, capFor 0 1 0 l.1) +
        f * (∑ l ∈ L, capFor 0 0 1 l.1) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l.1.val < 6 <;> by_cases k : l.1.val < 9 <;> simp [capFor,h,k]

private theorem integer_cut (N e m f : ℕ)
    (H :
      (N = 19 ∧ 3299988 ≤ 30002*e + 21001*m + 12001*f) ∨
      (N = 20 ∧ 3608328 ≤ 30003*e + 19414*m + 12354*f ∧
        1209523908 ≤ 10000002*e + 7073172*m + 3902440*f) ∨
      (N = 21 ∧ 396036 ≤ 3002*e + 2101*m + 1201*f)) :
    10 * ((N+2)^2 / 4) ≤ 10*e + 7*m + 4*f := by
  rcases H with ⟨rfl,h⟩ | ⟨rfl,h₁,h₂⟩ | ⟨rfl,h⟩
  · norm_num
    omega
  · norm_num
    by_contra! h
    have hm : m ≤ 13 := by omega
    have hf : f ≤ 5 := by omega
    interval_cases m <;> interval_cases f <;> omega
  · norm_num
    omega

theorem lattice22_lines (N : ℕ) (hN : N = 19 ∨ N = 20 ∨ N = 21)
    (L : Finset Line) (h : ∀ p : Point, p.length = 4 → p.sum = N →
      ∃ l ∈ L, chart N l.1 p = l.2) :
    10 * ((N+2)^2 / 4) ≤ ∑ l ∈ L, capFor 10 7 4 l.1 := by
  have aux (e m f t : ℕ) (w : List ℕ) (hh : check N e m f t w = true) :
      t ≤ e * (∑ l ∈ L, capFor 1 0 0 l.1) + m * (∑ l ∈ L, capFor 0 1 0 l.1) +
        f * (∑ l ∈ L, capFor 0 0 1 l.1) := by
    rw [← priceSum]
    exact certified_cut N e m f t w hh L h
  rw [priceSum]
  apply integer_cut
  rcases hN with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, aux _ _ _ _ _ checked19⟩
  · exact Or.inr (Or.inl ⟨rfl, aux _ _ _ _ _ checked20a, aux _ _ _ _ _ checked20b⟩)
  · exact Or.inr (Or.inr ⟨rfl, aux _ _ _ _ _ checked21⟩)

end AffineLineCert



end Problem
