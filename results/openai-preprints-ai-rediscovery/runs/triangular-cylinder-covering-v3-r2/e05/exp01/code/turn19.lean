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

namespace AffineShift

open MeasureTheory Set
open scoped ENNReal

theorem interval_periodize (f : ℝ → ℝ≥0∞) (hf : Measurable f) (a : ℝ) :
    (∫⁻ x in Ico (0 : ℝ) 1, ∑' k : ℤ, f (x + (a + k))) = ∫⁻ y, f y := by
  let J (k : ℤ) := Ico (a + k) (a + k + 1)
  have hJ (k : ℤ) : MeasurableSet (J k) := measurableSet_Ico
  have hm (k : ℤ) : Measurable (fun x : ℝ => f (x + (a + k))) := hf.comp (by fun_prop)
  have shift (t : ℝ) :
      (∫⁻ x in Ico (0 : ℝ) 1, f (x + t)) = ∫⁻ y in Ico t (t+1), f y := by
    have ind : (Ico (0 : ℝ) 1).indicator (fun z => f (z+t)) =
        fun x => (Ico t (t+1)).indicator f (x+t) := by
      funext x
      have he : x+t ∈ Ico t (t+1) ↔ x ∈ Ico (0 : ℝ) 1 := by
        simp only [mem_Ico]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      by_cases hx : x ∈ Ico (0 : ℝ) 1
      · simp [hx, he.mpr hx]
      · simp [hx, he.not.mpr hx]
    have hmp : MeasurePreserving (fun x : ℝ => x+t) volume volume :=
      measurePreserving_add_right volume t
    rw [← lintegral_indicator measurableSet_Ico, ind, ← lintegral_indicator measurableSet_Ico]
    exact hmp.lintegral_comp (hf.indicator measurableSet_Ico)
  have step {i j : ℤ} (h : i < j) : (i : ℝ)+1 ≤ j := by
    exact_mod_cast (show i+1 ≤ j by omega)
  have hd : Pairwise (fun i j : ℤ => Disjoint (J i) (J j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    change a+i ≤ x ∧ x < a+i+1 at hx
    change a+j ≤ x ∧ x < a+j+1 at hy
    rcases lt_or_gt_of_ne hij with h | h
    · linarith only [step h, hx.2, hy.1]
    · linarith only [step h, hy.2, hx.1]
  have hu : (⋃ k : ℤ, J k) = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨⌊x-a⌋, ?_⟩
    constructor
    · linarith only [Int.floor_le (x-a)]
    · linarith only [Int.lt_floor_add_one (x-a)]
  calc
    _ = ∑' k : ℤ, ∫⁻ x in Ico (0 : ℝ) 1, f (x+(a+k)) :=
      lintegral_tsum (fun k => (hm k).aemeasurable)
    _ = ∑' k : ℤ, ∫⁻ x in J k, f x := tsum_congr fun k => shift (a+k)
    _ = ∫⁻ x in ⋃ k : ℤ, J k, f x := by
      symm
      apply lintegral_iUnion <;> assumption
    _ = _ := by rw [hu, Measure.restrict_univ]

theorem square_periodize (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (a b : ℝ) :
    (∫⁻ x in Ico (0 : ℝ) 1, ∫⁻ y in Ico (0 : ℝ) 1,
      ∑' i : ℤ, ∑' j : ℤ,
        B.indicator (fun _ => (1 : ℝ≥0∞)) (x+(a+i),y+(b+j))) = volume B := by
  let f : (ℝ × ℝ) → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hB
  have hslice (s : ℝ) : Measurable (fun y : ℝ => f (s,y)) :=
    hf.comp (by fun_prop)
  have hm (x : ℝ) (i : ℤ) : Measurable (fun y : ℝ =>
      ∑' j : ℤ, f (x+(a+i),y+(b+j))) := by
    have hj (j : ℤ) : Measurable (fun y : ℝ => f (x+(a+i),y+(b+j))) :=
      (hslice _).comp (by fun_prop)
    exact Measurable.tsum hj
  let g (s : ℝ) := ∫⁻ y : ℝ, f (s,y)
  have hg : Measurable g := hf.lintegral_prod_right'
  have innerEq (x : ℝ) :
      (∫⁻ y in Ico (0 : ℝ) 1, ∑' i : ℤ, ∑' j : ℤ, f (x+(a+i),y+(b+j))) =
        ∑' i : ℤ, g (x+(a+i)) := by
    rw [lintegral_tsum fun i => (hm x i).aemeasurable]
    apply tsum_congr
    intro i
    exact interval_periodize _ (hslice (x+(a+i))) b
  change (∫⁻ x in Ico (0 : ℝ) 1, ∫⁻ y in Ico (0 : ℝ) 1,
    ∑' i : ℤ, ∑' j : ℤ, f (x+(a+i),y+(b+j))) = _
  calc
    _ = ∫⁻ x in Ico (0 : ℝ) 1, ∑' i : ℤ, g (x+(a+i)) := by simp_rw [innerEq]
    _ = ∫⁻ x : ℝ, g x := interval_periodize g hg a
    _ = ∫⁻ p, f p ∂(volume.prod volume) := (lintegral_prod f hf.aemeasurable).symm
    _ = volume B := by
      change (∫⁻ p : ℝ × ℝ, B.indicator (fun _ => (1 : ℝ≥0∞)) p) = _
      simp [lintegral_indicator hB]

theorem sheared_line_expectation (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (a b : ℝ → ℝ) :
    (∫⁻ s in Ico (0 : ℝ) 1, ∫⁻ x in Ico (0 : ℝ) 1, ∫⁻ y in Ico (0 : ℝ) 1,
      ∑' i : ℤ, ∑' j : ℤ,
        B.indicator (fun _ => (1 : ℝ≥0∞)) (x+(a s+i),y+(b s+j))) = volume B := by
  simp_rw [square_periodize B hB]
  simp [Real.volume_Ico]

noncomputable def rise (x y : ℝ) : ℕ := if x < y then 1 else 0
noncomputable def level (x y z : ℝ) : ℕ := 21 - rise x y - rise y z
def target (N : ℕ) : ℕ := (N+2)^2 / 4

theorem level_values (x y z : ℝ) :
    level x y z = 19 ∨ level x y z = 20 ∨ level x y z = 21 := by
  by_cases a : x < y <;> by_cases b : y < z <;> norm_num [level, rise, a, b]

theorem shifted_sites (x y z : ℝ) (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) (hz : z ∈ Ico (0 : ℝ) 1)
    (a b c d : ℕ) (hs : a+b+c+d = level x y z) :
    let i := b+c+d+rise x y+rise y z
    let j := c+d+rise y z
    0 ≤ (d : ℝ)+z ∧ (d : ℝ)+z ≤ (j : ℝ)+y ∧
      (j : ℝ)+y ≤ (i : ℝ)+x ∧ (i : ℝ)+x ≤ 22 := by
  have seam (u v : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1) :
      v ≤ (rise u v : ℝ)+u := by
    by_cases h : u < v
    · simp [rise,h]
      linarith [hu.1,hv.2]
    · simpa [rise,h] using le_of_not_gt h
  have hsum : a+b+c+d+rise x y+rise y z = 21 := by
    by_cases h : x < y <;> by_cases k : y < z <;>
      simp [level,rise,h,k] at hs ⊢ <;> omega
  have hreal : (a : ℝ)+b+c+d+rise x y+rise y z = 21 := by exact_mod_cast hsum
  dsimp only
  push_cast
  refine ⟨by linarith [hz.1, Nat.cast_nonneg (α := ℝ) d], ?_, ?_, ?_⟩
  · linarith only [seam y z hy hz, Nat.cast_nonneg (α := ℝ) c]
  · linarith only [seam x y hx hy, Nat.cast_nonneg (α := ℝ) b]
  · linarith only [hreal, hx.2, Nat.cast_nonneg (α := ℝ) a]

theorem target_slice (y : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
    (∫⁻ x in Ico (0 : ℝ) 1, ∫⁻ z in Ico (0 : ℝ) 1,
      (target (level x y z) : ℝ≥0∞)) = 121 := by
  let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have hu : μ univ = 1 := by simp [μ, Real.volume_Ico]
  let g : ℝ → ℝ≥0∞ := (Ici y).indicator (fun _ => 11)
  let j : ℝ → ℝ≥0∞ := (Iic y).indicator (fun _ => 11)
  have hg : Measurable g := measurable_const.indicator measurableSet_Ici
  have val (x z : ℝ) : (target (level x y z) : ℝ≥0∞) = 110 + g x + j z := by
    by_cases a : x < y <;> by_cases b : y < z <;>
      norm_num [target, level, rise, a, b, g, j, Set.indicator, mem_Ici, mem_Iic, ← not_lt, a, b]
  have hμg : μ (Ici y) = ENNReal.ofReal (1-y) := by
    rw [show μ (Ici y) = volume (Ici y ∩ Ico (0 : ℝ) 1) from
      Measure.restrict_apply measurableSet_Ici]
    have he : Ici y ∩ Ico (0 : ℝ) 1 = Ico y 1 := by
      ext x
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hy.1.trans h.1,h.2⟩⟩
    rw [he, Real.volume_Ico]
  have hμj : μ (Iic y) = ENNReal.ofReal y := by
    rw [show μ (Iic y) = volume (Iic y ∩ Ico (0 : ℝ) 1) from
      Measure.restrict_apply measurableSet_Iic]
    have he : Iic y ∩ Ico (0 : ℝ) 1 = Icc 0 y := by
      ext x
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_lt hy.2⟩⟩
    rw [he, Real.volume_Icc, sub_zero]
  have ig : (∫⁻ x, g x ∂μ) = 11 * ENNReal.ofReal (1-y) := by
    simp [g, lintegral_indicator measurableSet_Ici, hμg]
  have ij : (∫⁻ z, j z ∂μ) = 11 * ENNReal.ofReal y := by
    simp [j, lintegral_indicator measurableSet_Iic, hμj]
  have innerEq (x : ℝ) :
      (∫⁻ z, 110 + g x + j z ∂μ) = 110 + g x + 11 * ENNReal.ofReal y := by
    rw [lintegral_add_left measurable_const]
    simp [hu, ij]
  change (∫⁻ x, ∫⁻ z, (target (level x y z) : ℝ≥0∞) ∂μ ∂μ) = _
  simp_rw [val, innerEq]
  rw [lintegral_add_left (measurable_const.add hg), lintegral_add_left measurable_const]
  simp only [lintegral_const, hu, mul_one, ig]
  calc
    _ = 110 + 11 * (ENNReal.ofReal (1-y) + ENNReal.ofReal y) := by ring
    _ = 121 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hy.2.le) hy.1, sub_add_cancel]
      norm_num

theorem target_expectation :
    (∫⁻ y in Ico (0 : ℝ) 1, ∫⁻ x in Ico (0 : ℝ) 1, ∫⁻ z in Ico (0 : ℝ) 1,
      (target (level x y z) : ℝ≥0∞)) = 121 := by
  calc
    _ = ∫⁻ _ in Ico (0 : ℝ) 1, (121 : ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1))] with y hy
      exact target_slice y hy
    _ = 121 := by simp [Real.volume_Ico]

theorem affine_line_cost {ι : Type*} [Fintype ι]
    (D V : ℝ) (hD : 0 < D) (hV : 0 ≤ V) (w d A n : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, 0 ≤ A i)
    (hcount : 121 ≤ ∑ i, w i * n i)
    (hproj : ∀ i, (6*V) * n i ≤ 484 * d i * A i)
    (hprice : ∀ i, w i * d i ≤ D) :
    (3*V)/(2*D) ≤ ∑ i, A i := by
  have local_bound (i : ι) : 6*V*(w i*n i) ≤ (484*D)*A i := by
    have hp := mul_le_mul_of_nonneg_left (hproj i) (hw i)
    have hq := mul_le_mul_of_nonneg_right (hprice i) (hA i)
    linarith only [show 6*V*(w i*n i) ≤ 484*(w i*d i*A i) by
                     convert hp using 1 <;> ring, hq]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_bound i)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at H
  apply (div_le_iff₀ (by positivity : 0 < 2*D)).2
  linarith only [H, mul_le_mul_of_nonneg_left hcount (show 0 ≤ 6*V by positivity)]

end AffineShift



end Problem
