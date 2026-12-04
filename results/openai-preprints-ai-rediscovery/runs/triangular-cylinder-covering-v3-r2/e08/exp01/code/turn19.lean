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

-- from e06/library/l00
namespace AdaptedBox

def gram (d e f a b c x y z : ℝ) : ℝ :=
  d*x^2 + e*y^2 + f*z^2 + 2*a*x*y + 2*b*x*z + 2*c*y*z

def cof (a b c x y z : ℝ) : ℝ :=
  gram (1-c^2) (1-b^2) (1-a^2) (b*c-a) (a*c-b) (a*b-c) x y z

theorem affine_cube_certificate (d e f a b c : ℝ)
    (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (hG : ∀ x y z : ℝ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      0 < gram d e f a b c x y z) :
    (∀ x y z : ℝ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      0 < gram 1 1 1 (-a/2) (-b/2) (-c/2) x y z) ∧
    (∀ x y z : ℝ, gram d e f a b c x y z = 1 →
      (Real.pi * Real.sqrt 3 / 8) * 4 ≤
        Real.pi * Real.sqrt (cof (-a/2) (-b/2) (-c/2) x y z)) := by
  have hpad (x y z : ℝ) :
      gram d e f a b c x y z ≤ gram 1 1 1 a b c x y z := by
    unfold gram
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg x),
      mul_nonneg (sub_nonneg.mpr he) (sq_nonneg y),
      mul_nonneg (sub_nonneg.mpr hf) (sq_nonneg z)]
  have hp (x y z : ℝ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
      0 < gram 1 1 1 a b c x y z := lt_of_lt_of_le (hG _ _ _ h) (hpad _ _ _)
  have hn (x y z : ℝ) : 0 ≤ gram 1 1 1 a b c x y z := by
    by_cases h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0
    · exact (hp _ _ _ h).le
    · push_neg at h
      simp [gram, h.1, h.2.1, h.2.2]
  constructor
  · intro x y z h
    have hsum : 2 * gram 1 1 1 (-a/2) (-b/2) (-c/2) x y z =
        gram 1 1 1 a b c (-y) x 0 + gram 1 1 1 a b c (-z) 0 x +
        gram 1 1 1 a b c 0 (-z) y := by unfold gram; ring
    rcases h with hx | hy | hz
    · linarith only [hsum, hp (-y) x 0 (Or.inr (Or.inl hx)), hn (-z) 0 x, hn 0 (-z) y]
    · linarith only [hsum, hp (-y) x 0 (Or.inl (neg_ne_zero.mpr hy)), hn (-z) 0 x,
        hn 0 (-z) y]
    · linarith only [hsum, hn (-y) x 0, hp (-z) 0 x (Or.inl (neg_ne_zero.mpr hz)),
        hn 0 (-z) y]
  · let A := 1-a^2
    let B := 1-b^2
    let C := c-a*b
    have hA : 0 < A := by
      have hh := hp (-a) 1 0 (Or.inr (Or.inl one_ne_zero))
      dsimp [A, gram] at *
      nlinarith only [hh]
    have hs (u v : ℝ) : 0 ≤ A*u^2 + 2*C*u*v + B*v^2 := by
      have hh := hn (-a*u-b*v) u v
      dsimp [A, B, C, gram] at *
      nlinarith only [hh]
    have hdet : 0 ≤ A*B-C^2 := by
      by_contra! h
      nlinarith only [mul_neg_of_pos_of_neg hA h, hs (-C) A]
    intro x y z hunit
    have hco : 0 ≤ cof a b c x y z := by
      have hh := add_nonneg (hs (z-b*x) (a*x-y)) (mul_nonneg hdet (sq_nonneg x))
      dsimp [A, B, C, cof, gram] at hh ⊢
      nlinarith only [hh]
    have hid : 4 * cof (-a/2) (-b/2) (-c/2) x y z =
        3 * gram 1 1 1 a b c x y z + cof a b c x y z := by
      unfold cof gram
      ring
    have hq : (3:ℝ)/4 ≤ cof (-a/2) (-b/2) (-c/2) x y z := by
      linarith only [hid, hco, hunit, hpad x y z]
    have hm := Real.sqrt_le_sqrt hq
    rw [Real.sqrt_div (by norm_num), show Real.sqrt (4:ℝ) = 2 by norm_num] at hm
    linarith only [mul_le_mul_of_nonneg_left hm Real.pi_pos.le]

end AdaptedBox

-- from e06/library/l01
open MeasureTheory Set
open scoped ENNReal

namespace ProductGrid

noncomputable def spend {Ω E L : Type*} [Fintype L]
    (B : Set E) (obs : L → Ω → E) (w : L → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑ l, (obs l ⁻¹' B).indicator (fun _ => w l) ω

theorem measurable_spend {Ω E L : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype L] {B : Set E} (hB : MeasurableSet B) (obs : L → Ω → E)
    (ho : ∀ l, Measurable (obs l)) (w : L → ℝ≥0∞) :
    Measurable (spend B obs w) := by
  unfold spend
  fun_prop (disch := exact hB.preimage (ho _))

theorem spend_as {Ω E L : Type*} [Fintype L]
    (B : Set E) (obs : L → Ω → E) (w : L → ℝ≥0∞) (ω : Ω) :
    spend B obs w ω = ∑ l, ((fun i => obs i ω) ⁻¹' B).indicator w l := by
  classical
  unfold spend
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : obs l ω ∈ B <;> simp [Set.indicator, Set.mem_preimage, h]

theorem integral_spend_le {Ω E L : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype L] (μ : Measure Ω) (ν : Measure E)
    (B : Set E) (hB : MeasurableSet B) (R : L → Set E)
    (hR : ∀ l, MeasurableSet (R l)) (hd : Pairwise (fun i j => Disjoint (R i) (R j)))
    (obs : L → Ω → E) (ho : ∀ l, Measurable (obs l)) (w : L → ℝ≥0∞)
    (hlaw : ∀ l, w l • μ.map (obs l) = ν.restrict (R l)) :
    (∫⁻ ω, spend B obs w ω ∂μ) ≤ ν B := by
  classical
  let D := fun l => B ∩ R l
  have he (l : L) : (∫⁻ ω, (obs l ⁻¹' B).indicator (fun _ => w l) ω ∂μ) = ν (D l) := by
    rw [lintegral_indicator (hB.preimage (ho l)), lintegral_const, Measure.restrict_apply_univ]
    change w l * μ (obs l ⁻¹' B) = ν (B ∩ R l)
    rw [← Measure.map_apply (ho l) hB, ← Measure.restrict_apply hB, ← hlaw l]
    rfl
  have hd' : ((Finset.univ : Finset L) : Set L).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (hd hij).mono inter_subset_right inter_subset_right
  calc
    _ = ∑ l, ν (D l) := by
      unfold spend
      rw [lintegral_finsetSum _ (fun l _ => measurable_const.indicator (hB.preimage (ho l)))]
      simp only [he]
    _ = ν (⋃ l ∈ (Finset.univ : Finset L), D l) :=
      (measure_biUnion_finset hd' (fun l _ => hB.inter (hR l))).symm
    _ ≤ _ := measure_mono (by
      simp only [iUnion_subset_iff]
      intro l _
      exact inter_subset_left)

structure Axis (I : Type*) where
  cell : I → Set ℝ
  meas : ∀ i, MeasurableSet (cell i)
  sep : Pairwise (fun i j => Disjoint (cell i) (cell j))
  pos : ∀ i, volume (cell i) ≠ 0
  fin : ∀ i, volume (cell i) ≠ ⊤

variable {I J K Ω : Type*} [Fintype I] [Fintype J] [Fintype K]

noncomputable def Axis.marginal (G : Axis I) (i : I) : Measure ℝ :=
  (volume (G.cell i))⁻¹ • volume.restrict (G.cell i)

instance (G : Axis I) (i : I) : IsProbabilityMeasure (G.marginal i) := by
  constructor
  simp [Axis.marginal, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (G.pos i) (G.fin i)]

theorem Axis.cancel (G : Axis I) (i : I) :
    volume (G.cell i) • G.marginal i = volume.restrict (G.cell i) := by
  simp [Axis.marginal, smul_smul, ENNReal.mul_inv_cancel (G.pos i) (G.fin i)]

noncomputable def Axis.samples (G : Axis I) := Measure.pi G.marginal

instance (G : Axis I) : IsProbabilityMeasure G.samples := by
  unfold Axis.samples
  infer_instance

theorem Axis.evalLaw (G : Axis I) (i : I) :
    MeasurePreserving (Function.eval i) G.samples (G.marginal i) :=
  measurePreserving_eval _ _

theorem Axis.support_of [MeasurableSpace Ω] (G : Axis I)
    {μ : Measure Ω} {F : Ω → I → ℝ} (hF : MeasurePreserving F μ G.samples) :
    ∀ᵐ ω ∂μ, ∀ i, F ω i ∈ G.cell i := by
  apply ae_all_iff.mpr
  intro i
  have he : MeasurePreserving (fun ω => F ω i) μ (G.marginal i) := (G.evalLaw i).comp hF
  rw [ae_iff]
  change μ ((fun ω => F ω i) ⁻¹' (G.cell i)ᶜ) = 0
  rw [he.measure_preimage (G.meas i).compl.nullMeasurableSet]
  simp [Axis.marginal, smul_apply, smul_eq_mul, Measure.restrict_apply (G.meas i).compl]

noncomputable def weight (G : Axis I) (H : Axis J) (p : I × J) : ℝ≥0∞ :=
  volume (G.cell p.1) * volume (H.cell p.2)

theorem pair_spend_le [MeasurableSpace Ω] (G : Axis I) (H : Axis J)
    (μ : Measure Ω) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (obs : I × J → Ω → ℝ × ℝ)
    (hp : ∀ p : I × J, MeasurePreserving (obs p) μ
      ((G.marginal p.1).prod (H.marginal p.2))) :
    (∫⁻ ω, spend B obs (weight G H) ω ∂μ) ≤ volume B := by
  refine integral_spend_le μ volume B hB (fun p : I × J => G.cell p.1 ×ˢ H.cell p.2)
    (fun p => (G.meas p.1).prod (H.meas p.2)) ?_ obs (fun p => (hp p).measurable)
    (weight G H) ?_
  · intro p q hpq
    by_cases h : p.1 = q.1
    · exact Set.disjoint_prod.mpr (Or.inr (H.sep (fun he => hpq (Prod.ext h he))))
    · exact Set.disjoint_prod.mpr (Or.inl (G.sep h))
  · intro p
    calc
      weight G H p • μ.map (obs p) =
          volume (G.cell p.1) • (volume (H.cell p.2) •
            (G.marginal p.1).prod (H.marginal p.2)) := by
              rw [weight, (hp p).map_eq, smul_smul]
      _ = volume (G.cell p.1) • (G.marginal p.1).prod (volume.restrict (H.cell p.2)) := by
            rw [← Measure.prod_smul_right, H.cancel]
      _ = (volume.restrict (G.cell p.1)).prod (volume.restrict (H.cell p.2)) := by
            rw [← Measure.prod_smul_left, G.cancel]
      _ = volume.restrict (G.cell p.1 ×ˢ H.cell p.2) := Measure.prod_restrict _ _

noncomputable def price {L : Type*} [Fintype L] (w : L → ℝ≥0∞) (A : Set L) :=
  ∑ p, A.indicator w p

theorem compress (G : Axis I) (H : Axis J) (V : Axis K)
    (T : Set (I × J × K)) (D : ℝ≥0∞)
    (cut : ∀ (A : Set (I × J)) (B : Set (I × K)) (C : Set (J × K)),
      (∀ i j k, (i,j,k) ∈ T → (i,j) ∈ A ∨ (i,k) ∈ B ∨ (j,k) ∈ C) →
      D ≤ price (weight G H) A + price (weight G V) B + price (weight H V) C)
    (A B C : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C)
    (cover : ∀ i j k, (i,j,k) ∈ T → ∀ x ∈ G.cell i, ∀ y ∈ H.cell j,
      ∀ z ∈ V.cell k, (x,y) ∈ A ∨ (x,z) ∈ B ∨ (y,z) ∈ C) :
    D ≤ volume A + volume B + volume C := by
  let S := (I → ℝ) × (J → ℝ) × (K → ℝ)
  let μ : Measure S := G.samples.prod (H.samples.prod V.samples)
  have ex : MeasurePreserving (fun ω : S => ω.1) μ G.samples := measurePreserving_fst
  have eyz : MeasurePreserving (fun ω : S => ω.2) μ (H.samples.prod V.samples) :=
    measurePreserving_snd
  have ey : MeasurePreserving (fun ω : S => ω.2.1) μ H.samples := measurePreserving_fst.comp eyz
  have ez : MeasurePreserving (fun ω : S => ω.2.2) μ V.samples := measurePreserving_snd.comp eyz
  let xy (p : I × J) (ω : S) := (ω.1 p.1, ω.2.1 p.2)
  let xz (p : I × K) (ω : S) := (ω.1 p.1, ω.2.2 p.2)
  let yz (p : J × K) (ω : S) := (ω.2.1 p.1, ω.2.2 p.2)
  have hxy (p : I × J) : MeasurePreserving (xy p) μ ((G.marginal p.1).prod (H.marginal p.2)) :=
    (G.evalLaw p.1).prod ((H.evalLaw p.2).comp measurePreserving_fst)
  have hxz (p : I × K) : MeasurePreserving (xz p) μ ((G.marginal p.1).prod (V.marginal p.2)) :=
    (G.evalLaw p.1).prod ((V.evalLaw p.2).comp measurePreserving_snd)
  have hyz (p : J × K) : MeasurePreserving (yz p) μ ((H.marginal p.1).prod (V.marginal p.2)) :=
    ((H.evalLaw p.1).prod (V.evalLaw p.2)).comp eyz
  let f := spend A xy (weight G H)
  let g := spend B xz (weight G V)
  let h := spend C yz (weight H V)
  have hf : Measurable f := measurable_spend hA _ (fun p => (hxy p).measurable) _
  have hg : Measurable g := measurable_spend hB _ (fun p => (hxz p).measurable) _
  have hbound : ∀ᵐ ω ∂μ, D ≤ f ω + g ω + h ω := by
    filter_upwards [G.support_of ex, H.support_of ey, V.support_of ez] with ω hu hv hw
    simpa only [f,g,h,spend_as,price] using
      cut ((fun p => xy p ω) ⁻¹' A) ((fun p => xz p ω) ⁻¹' B) ((fun p => yz p ω) ⁻¹' C)
        (fun i j k ht => cover i j k ht _ (hu i) _ (hv j) _ (hw k))
  calc
    D = ∫⁻ _ : S, D ∂μ := by simp [μ]
    _ ≤ ∫⁻ ω, f ω + g ω + h ω ∂μ := lintegral_mono_ae hbound
    _ = (∫⁻ ω, f ω ∂μ) + (∫⁻ ω, g ω ∂μ) + ∫⁻ ω, h ω ∂μ := by
      rw [lintegral_add_left (μ := μ) (f := fun ω => f ω + g ω) (hf.add hg) h,
        lintegral_add_left (μ := μ) hf g]
    _ ≤ _ := add_le_add (add_le_add (pair_spend_le G H μ A hA xy hxy)
      (pair_spend_le G V μ B hB xz hxz)) (pair_spend_le H V μ C hC yz hyz)

theorem realize_pairs (G : Axis I) (H : Axis J) (A : Set (I × J)) :
    ∃ B : Set (ℝ × ℝ), MeasurableSet B ∧ volume B ≤ price (weight G H) A ∧
      ∀ i j, (i,j) ∈ A → G.cell i ×ˢ H.cell j ⊆ B := by
  classical
  let R (p : I × J) : Set (ℝ × ℝ) :=
    if p ∈ A then G.cell p.1 ×ˢ H.cell p.2 else ∅
  refine ⟨⋃ p, R p, MeasurableSet.iUnion (fun p => ?_), ?_, ?_⟩
  · by_cases hp : p ∈ A <;> simp [R, hp, (G.meas p.1).prod (H.meas p.2)]
  · calc
      volume (⋃ p, R p) ≤ ∑ p, volume (R p) := measure_iUnion_fintype_le volume R
      _ = price (weight G H) A := by
        unfold price
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : p ∈ A
        · simp only [R, if_pos hp, indicator_of_mem hp, weight, Measure.volume_eq_prod ℝ ℝ,
            Measure.prod_prod]
        · simp [R, hp]
  · intro i j hp
    have hs : R (i,j) ⊆ ⋃ p, R p := subset_iUnion R (i,j)
    simpa [R, hp] using hs

theorem compression_exact (G : Axis I) (H : Axis J) (V : Axis K)
    (T : Set (I × J × K)) (D : ℝ≥0∞) :
    (∀ (A : Set (I × J)) (B : Set (I × K)) (C : Set (J × K)),
      (∀ i j k, (i,j,k) ∈ T → (i,j) ∈ A ∨ (i,k) ∈ B ∨ (j,k) ∈ C) →
      D ≤ price (weight G H) A + price (weight G V) B + price (weight H V) C) ↔
    (∀ (A B C : Set (ℝ × ℝ)), MeasurableSet A → MeasurableSet B → MeasurableSet C →
      (∀ i j k, (i,j,k) ∈ T → ∀ x ∈ G.cell i, ∀ y ∈ H.cell j, ∀ z ∈ V.cell k,
        (x,y) ∈ A ∨ (x,z) ∈ B ∨ (y,z) ∈ C) → D ≤ volume A + volume B + volume C) := by
  constructor
  · exact compress G H V T D
  · intro borel A B C cover
    obtain ⟨a, ma, va, sa⟩ := realize_pairs G H A
    obtain ⟨b, mb, vb, sb⟩ := realize_pairs G V B
    obtain ⟨c, mc, vc, sc⟩ := realize_pairs H V C
    refine le_trans (borel a b c ma mb mc ?_) (add_le_add (add_le_add va vb) vc)
    intro i j k ht x hx y hy z hz
    rcases cover i j k ht with h | h | h
    · exact Or.inl (sa i j h ⟨hx,hy⟩)
    · exact Or.inr (Or.inl (sb i k h ⟨hx,hz⟩))
    · exact Or.inr (Or.inr (sc j k h ⟨hy,hz⟩))

end ProductGrid

namespace Shift13Cut

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Site := Fin 4 → ℕ
abbrev Dir := Fin 4 → ℤ
abbrev Row := ℕ × ℕ × ℕ × ℕ
abbrev Entry := Row × List ℕ

inductive Kind where
  | edge | mid | face
  deriving DecidableEq

def cost (r : Row) : Kind → ℕ
  | .edge => r.1
  | .mid => r.2.1
  | .face => r.2.2.1

def delta : Kind → Dir
  | .edge => ![0,0,1,-1]
  | .mid => ![1,1,-1,-1]
  | .face => ![-3,1,1,1]

def OnLine (d : Dir) (p q : Site) : Prop :=
  ∃ h : ℤ, ∀ j, (q j : ℤ) = (p j : ℤ) + h * d j

inductive Shape (n : ℕ) where
  | edge (a b : ℕ) (valid : a+b ≤ n)
  | mid (l b : ℕ) (valid : 2*l+b ≤ n)
  | face (c d : ℕ) (valid : c+d ≤ n)

def kind {n : ℕ} : Shape n → Kind
  | .edge .. => .edge
  | .mid .. => .mid
  | .face .. => .face

def length {n : ℕ} : Shape n → ℕ
  | .edge a b _ => n-a-b+1
  | .mid l _ _ => l+1
  | .face c d _ => (n-c-d)/3+1

def path {n : ℕ} (s : Shape n) (t : ℕ) : Site :=
  match s with
  | .edge a b _ => ![a,b,t,n-a-b-t]
  | .mid l b _ => ![t,t+b,l-t,l-t+(n-2*l-b)]
  | .face c d _ => ![n-c-d-3*t,t,t+c,t+d]

def points {n : ℕ} (s : Shape n) (σ : Equiv.Perm (Fin 4)) : Finset Site :=
  Finset.univ.image (fun t : Fin (length s) => path s t ∘ σ)

def ordered : Kind → Site → Prop
  | .edge, _ => True
  | .mid, p => p 0 ≤ p 1 ∧ p 2 ≤ p 3
  | .face, p => p 1 ≤ p 2 ∧ p 1 ≤ p 3

def tidy (k : Kind) (p : Site) : Equiv.Perm (Fin 4) :=
  match k with
  | .edge => Equiv.refl _
  | .mid =>
    (if p 0 ≤ p 1 then Equiv.refl _ else Equiv.swap 0 1).trans
      (if p 2 ≤ p 3 then Equiv.refl _ else Equiv.swap 2 3)
  | .face =>
    if p 1 ≤ p 2 ∧ p 1 ≤ p 3 then Equiv.refl _
    else if p 2 ≤ p 3 then Equiv.swap 1 2 else Equiv.swap 1 3

private theorem tidy_spec (k : Kind) (p : Site) :
    ordered k (p ∘ tidy k p) ∧ ∀ j, delta k (tidy k p j) = delta k j := by
  cases k with
  | edge => exact ⟨trivial, fun _ => rfl⟩
  | mid =>
    unfold tidy
    split_ifs <;> constructor
    all_goals first
      | intro j; fin_cases j <;> decide
      | norm_num [ordered, Function.comp_apply, Equiv.swap_apply_def] <;> omega
  | face =>
    unfold tidy
    split_ifs <;> constructor
    all_goals first
      | intro j; fin_cases j <;> decide
      | norm_num [ordered, Function.comp_apply, Equiv.swap_apply_def] <;> omega

private theorem canonical_line (n : ℕ) (k : Kind) (p : Site)
    (hn : p 0 + p 1 + p 2 + p 3 = n) (ho : ordered k p) :
    ∃ s : Shape n, kind s = k ∧
      ∀ q : Site, OnLine (delta k) p q → ∃ t : Fin (length s), path s t = q := by
  cases k with
  | edge =>
    let s : Shape n := .edge (p 0) (p 1) (by omega)
    refine ⟨s,rfl,?_⟩
    rintro q ⟨h,hh⟩
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh 2
    have h₃ := hh 3
    simp [delta] at h₀ h₁ h₂ h₃
    refine ⟨⟨q 2, by dsimp [s,length]; omega⟩, ?_⟩
    funext j
    fin_cases j <;> simp [s,path] <;> omega
  | mid =>
    change p 0 ≤ p 1 ∧ p 2 ≤ p 3 at ho
    let s : Shape n := .mid (p 0 + p 2) (p 1 - p 0) (by omega)
    refine ⟨s,rfl,?_⟩
    rintro q ⟨h,hh⟩
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh 2
    have h₃ := hh 3
    simp [delta] at h₀ h₁ h₂ h₃
    refine ⟨⟨q 0, by dsimp [s,length]; omega⟩, ?_⟩
    funext j
    fin_cases j <;> simp [s,path] <;> omega
  | face =>
    change p 1 ≤ p 2 ∧ p 1 ≤ p 3 at ho
    let s : Shape n := .face (p 2 - p 1) (p 3 - p 1) (by omega)
    refine ⟨s,rfl,?_⟩
    rintro q ⟨h,hh⟩
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh 2
    have h₃ := hh 3
    simp [delta] at h₀ h₁ h₂ h₃
    refine ⟨⟨q 1, by dsimp [s,length]; omega⟩, ?_⟩
    funext j
    fin_cases j <;> simp [s,path] <;> omega

private theorem classify_line (n : ℕ) (k : Kind) (d : Dir) (p : Site)
    (hn : ∑ j, p j = n) (π : Equiv.Perm (Fin 4))
    (hd : ∀ j, d (π j) = delta k j) :
    ∃ (s : Shape n) (σ : Equiv.Perm (Fin 4)), kind s = k ∧
      ∀ q : Site, OnLine d p q → q ∈ points s σ := by
  classical
  let ρ := tidy k (p ∘ π)
  let τ := ρ.trans π
  obtain ⟨ho,hδ⟩ := tidy_spec k (p ∘ π)
  have he (j : Fin 4) : d (τ j) = delta k j := (hd (ρ j)).trans (hδ j)
  have hn' : (p ∘ τ) 0 + (p ∘ τ) 1 + (p ∘ τ) 2 + (p ∘ τ) 3 = n := by
    have h := (Equiv.sum_comp τ p).trans hn
    simpa [Function.comp_apply, Fin.sum_univ_succ, Nat.add_assoc] using h
  obtain ⟨s,hk,hs⟩ := canonical_line n k (p ∘ τ) hn' ho
  refine ⟨s,τ.symm,hk,?_⟩
  rintro q ⟨h,hl⟩
  obtain ⟨t,ht⟩ := hs (q ∘ τ) ⟨h, fun j => by
    simpa only [Function.comp_apply, he] using hl (τ j)⟩
  apply Finset.mem_image.mpr
  refine ⟨t, Finset.mem_univ _, ?_⟩
  funext j
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun ht (τ.symm j)

def sumLt : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => sumLt n f + f n

private theorem sumLt_fin (n : ℕ) (f : ℕ → ℕ) : sumLt n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumLt]
  | succ n ih =>
    rw [sumLt, ih, Fin.sum_univ_castSucc]
    rfl

def sorted4 (v : Site) : Site :=
  let p := min (v 0) (v 1)
  let q := max (v 0) (v 1)
  let r := min (v 2) (v 3)
  let s := max (v 2) (v 3)
  ![min p r, min (max p r) (min q s), max (max p r) (min q s), max q s]

private theorem sorted_le (v : Site) (i : Fin 4) (t : ℕ) :
    sorted4 v i ≤ t ↔ i.val < ∑ j : Fin 4, (if v j ≤ t then 1 else 0 : ℕ) := by
  let b : Fin 4 → ℕ := fun j => if v j ≤ t then 1 else 0
  have hs : ∑ j, b j = b 0 + (b 1 + (b 2 + b 3)) := by simp [Fin.sum_univ_succ]
  change sorted4 v i ≤ t ↔ i.val < ∑ j, b j
  rw [hs]
  clear hs
  by_cases h₀ : v 0 ≤ t <;> by_cases h₁ : v 1 ≤ t <;>
    by_cases h₂ : v 2 ≤ t <;> by_cases h₃ : v 3 ≤ t <;>
    fin_cases i <;> norm_num [b, sorted4, min_le_iff, max_le_iff, *]

private theorem sorted_perm (v : Site) (π : Equiv.Perm (Fin 4)) :
    sorted4 (v ∘ π) = sorted4 v := by
  funext i
  have he (t : ℕ) : sorted4 (v ∘ π) i ≤ t ↔ sorted4 v i ≤ t := by
    rw [sorted_le, sorted_le]
    let F : Fin 4 → ℕ := fun j => if v j ≤ t then 1 else 0
    change (i.val < ∑ j, F (π j)) ↔ i.val < ∑ j, F j
    rw [Equiv.sum_comp π F]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

def rank (n a b c : ℕ) : ℕ :=
  let width := fun i j : ℕ => (n-i-j)/2 + 1 - j
  sumLt a (fun i => sumLt ((n-i)/3+1-i) (fun k => width i (i+k))) +
    sumLt (b-a) (fun k => width a (a+k)) + (c-b)

def weight (n : ℕ) (t : List ℕ) (x : Site) : ℕ :=
  t.getD (rank n (sorted4 x 0) (sorted4 x 1) (sorted4 x 2)) 0

def mass (n : ℕ) (w : Site → ℕ) : ℕ :=
  sumLt (n+1) fun a => sumLt (n-a+1) fun b => sumLt (n-a-b+1) fun c =>
    w ![a,b,c,n-a-b-c]

abbrev Index (n : ℕ) :=
  (a : Fin (n+1)) × (b : Fin (n-a.val+1)) × Fin (n-a.val-b.val+1)

def site {n : ℕ} (p : Index n) : Site :=
  ![p.1.val, p.2.1.val, p.2.2.val, n-p.1.val-p.2.1.val-p.2.2.val]

private theorem site_sum {n : ℕ} (p : Index n) : ∑ j, site p j = n := by
  rcases p with ⟨a,b,c⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp [site, Fin.sum_univ_succ] <;> omega

private theorem site_injective (n : ℕ) : Function.Injective (@site n) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  have ha : a = a' := Fin.ext (congrFun h 0)
  subst a'
  have hb : b = b' := Fin.ext (congrFun h 1)
  subst b'
  have hc : c = c' := Fin.ext (congrFun h 2)
  subst c'
  rfl

private theorem total_on_sites (n : ℕ) (w : Site → ℕ) :
    mass n w = ∑ x ∈ Finset.univ.image (@site n), w x := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ h => site_injective n h)]
  simp only [mass, sumLt_fin, Fintype.sum_sigma]
  rfl

private theorem path_injective {n : ℕ} (s : Shape n) (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (fun t : Fin (length s) => path s t ∘ σ) := by
  intro t u h
  have he (j : Fin 4) : path s t j = path s u j := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (σ.symm j)
  cases s with
  | edge a b v => exact Fin.ext (he 2)
  | mid l b v => exact Fin.ext (he 0)
  | face c d v => exact Fin.ext (he 1)

private theorem row_on_line {n : ℕ} (s : Shape n) (σ : Equiv.Perm (Fin 4)) (t : List ℕ) :
    ∑ x ∈ points s σ, weight n t x = sumLt (length s) (fun j => weight n t (path s j)) := by
  classical
  rw [points, Finset.sum_image (fun _ _ _ _ h => path_injective s σ h), sumLt_fin]
  simp only [weight, sorted_perm]

private theorem covered_weight {X L : Type*} [Fintype L] (U : Finset X) (C : L → Finset X)
    (w : X → ℕ) (hc : ∀ x ∈ U, ∃ i, x ∈ C i) :
    ∑ x ∈ U, w x ≤ ∑ i, ∑ x ∈ C i, w x := by
  classical
  calc
    _ ≤ ∑ x ∈ U, ∑ i, if x ∈ C i then w x else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i,hi⟩ := hc x hx
      exact (if_pos hi : (if x ∈ C i then w x else 0) = w x).symm.le.trans
        (Finset.single_le_sum (f := fun j => if x ∈ C j then w x else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    _ = ∑ i, ∑ x ∈ U, if x ∈ C i then w x else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset (fun x hx => (Finset.mem_filter.mp hx).2)

def verify (n : ℕ) (u : Entry) : Bool :=
  let w := weight n u.2
  decide (u.1.2.2.2 ≤ mass n w) &&
    ((List.range (n+1)).all fun a => (List.range (n-a+1)).all fun b =>
      decide (sumLt (n-a-b+1) (fun j => w ![a,b,j,n-a-b-j]) ≤ u.1.1)) &&
    ((List.range (n/2+1)).all fun l => (List.range (n-2*l+1)).all fun b =>
      decide (sumLt (l+1) (fun j => w ![j,j+b,l-j,l-j+(n-2*l-b)]) ≤ u.1.2.1)) &&
    ((List.range (n+1)).all fun c => (List.range (n-c+1)).all fun d =>
      decide (sumLt ((n-c-d)/3+1) (fun j => w ![n-c-d-3*j,j,j+c,j+d]) ≤ u.1.2.2.1))

private theorem verify_sound {n : ℕ} {u : Entry} (h : verify n u = true) :
    u.1.2.2.2 ≤ mass n (weight n u.2) ∧
    ∀ s : Shape n, sumLt (length s) (fun j => weight n u.2 (path s j)) ≤ cost u.1 (kind s) := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht,he⟩,hm⟩,hf⟩ := h
  refine ⟨ht, ?_⟩
  intro s
  cases s with
  | edge a b v => exact he a (by omega) b (by omega)
  | mid l b v => exact hm l (by omega) b (by omega)
  | face c d v => exact hf c (by omega) d (by omega)

def t19 : List ℕ :=
  [0,0,0,0,0,0,43,1478,977,0,218,0,507,586,0,263,111,430,763,0,113,0,416,
   985,312,671,392,41,164,940,264,151,521,816,265,268,1069,0,65,0,1279,226,0,
   0,0,65,710,0,391,0,0,233,629,595,847,235,299,497,489,470,464,650,427,143,
   649,469,309,0,423,685,367,0,631,565,673,367,173,362,719,176,244,704,466,0,
   150,582,572,357,830,294,56,410,26,0]

def t20a : List ℕ :=
  [12786,6986,0,0,1676,0,0,16781,6005,5762,0,26532,0,0,0,0,2404,4272,9804,
   0,0,4054,12049,1704,3690,11386,4495,25237,894,0,5692,12090,17558,9708,0,
   10954,16766,0,17106,22357,9290,0,5757,0,0,0,0,0,0,0,8097,10491,9758,0,0,0,
   4319,14215,14023,17441,606,19670,8309,9069,11296,2096,7834,14888,5446,2161,
   12116,8005,4720,10859,0,11692,8709,11882,10777,0,13874,11862,0,12754,2439,
   7196,15898,4882,6116,4687,1750,12705,109,13458,4892,2129,16155,0,1487,13705,
   10244,7407,0,13645,5451,11367,117,0]

def t20b : List ℕ :=
  [14134,29990,8285,0,0,0,0,13791,18797,0,0,35448,680,0,0,0,0,0,15659,3221,
   0,0,0,2996,18255,25822,10576,36766,0,6965,11578,18464,32022,15970,5354,
   25054,24332,13363,19860,29693,15677,0,8270,0,0,0,0,0,0,2334,19179,17538,
   20997,0,0,0,12462,28153,20726,22977,4745,24630,16904,16199,17677,9682,
   10206,27313,9658,13190,20933,5950,2872,22704,0,0,32421,25568,8448,5571,
   25979,26892,5456,25906,11096,15647,24840,8587,9734,7919,166,9312,0,16402,
   10871,0,26087,0,6312,17611,13152,12999,0,27841,6433,8023,0,0]

def t20c : List ℕ :=
  [63735,45264,0,0,0,0,0,38518,23342,34139,0,93855,34277,0,0,0,5376,0,26092,
   134,0,15294,29774,5695,17784,43273,14356,89088,26508,12411,2532,46223,76359,
   25669,6071,35904,73467,11656,71429,81365,44311,35191,17836,0,0,0,0,0,12868,
   7663,47027,22954,41260,0,0,0,0,45285,56796,68640,0,65492,42647,42010,44363,
   20971,35344,52872,27833,23456,45535,42884,16383,33944,0,17124,57179,60491,
   43035,0,54339,42414,4995,60272,29098,35800,58633,18172,24385,23718,14957,
   45410,0,46290,26356,0,61817,3223,9154,60741,25849,38807,0,49974,22734,
   46176,14575,0]

def t21 : List ℕ :=
  [0,0,0,20,0,0,0,0,1395,1084,0,265,0,562,170,0,334,226,229,559,305,0,0,45,
   386,511,771,455,330,0,640,0,264,508,419,167,277,151,259,954,0,1432,490,39,
   0,639,0,0,1143,811,0,0,0,0,0,125,153,0,0,0,0,0,487,835,730,0,389,449,679,
   243,175,0,529,609,404,795,705,476,338,0,800,604,0,290,547,290,199,567,771,
   117,487,637,408,154,976,496,462,109,0,376,412,222,151,251,330,0,994,0,526,
   574,0,361,344,0,99,715,431,0,162,0]

def entries (n : ℕ) : List Entry :=
  if n = 19 then [((4997,3497,1999,549336),t19)]
  else if n = 20 then [((99998,69998,39999,12086846),t20a),
    ((169998,109998,69999,20446566),t20b), ((409998,289999,159999,49589832),t20c)]
  else [((4998,3498,1999,659312),t21)]

def charge (q : Row) (e m f : ℕ) := q.1*e + q.2.1*m + q.2.2.1*f

def checkCut (T : ℕ) (rows : List Entry) : Bool :=
  (List.range ((T-1)/10+1)).all fun e =>
    (List.range ((T-1-10*e)/7+1)).all fun m =>
      rows.any fun u => decide (charge u.1 e m ((T-1-10*e-7*m)/4) < u.1.2.2.2)

def checkedLevel (n : ℕ) : Bool :=
  ((entries n).all (verify n)) && checkCut (110*(n-9)) (entries n)

private theorem checked : checkedLevel 19 = true ∧ checkedLevel 20 = true ∧
    checkedLevel 21 = true := by decide +kernel

private theorem checkCut_sound {T : ℕ} {rows : List Entry} (hc : checkCut T rows = true)
    (e m f : ℕ) (hr : ∀ u ∈ rows, u.1.2.2.2 ≤ charge u.1 e m f) :
    T ≤ 10*e+7*m+4*f := by
  by_contra! h
  simp only [checkCut, List.all_eq_true, List.mem_range, List.any_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨u,hu,hbad⟩ := hc e (by omega) m (by omega)
  have hf : f ≤ (T-1-10*e-7*m)/4 := by omega
  have hm := Nat.mul_le_mul_left u.1.2.2.1 hf
  have hle : charge u.1 e m f ≤ charge u.1 e m ((T-1-10*e-7*m)/4) :=
    Nat.add_le_add_left hm _
  exact (not_lt_of_ge ((hr u hu).trans hle)) hbad

def tally {L : Type*} [Fintype L] (k : L → Kind) (tag : Kind) : ℕ :=
  ∑ l, if k l = tag then 1 else 0

private theorem sum_cost {L : Type*} [Fintype L] (k : L → Kind) (q : Row) :
    ∑ l, cost q (k l) = charge q (tally k .edge) (tally k .mid) (tally k .face) := by
  classical
  unfold charge tally
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  cases h : k l <;> simp [cost,h]

theorem finite_cut {L : Type*} [Fintype L] (n : ℕ) (hn : n = 19 ∨ n = 20 ∨ n = 21)
    (k : L → Kind) (d : L → Dir) (p : L → Site) (π : L → Equiv.Perm (Fin 4))
    (hp : ∀ l, ∑ j, p l j = n) (hd : ∀ l j, d l (π l j) = delta (k l) j)
    (cover : ∀ x : Site, (∑ j, x j) = n → ∃ l, OnLine (d l) (p l) x) :
    110*(n-9) ≤ 10*tally k .edge + 7*tally k .mid + 4*tally k .face := by
  classical
  have hc : checkedLevel n = true := by
    rcases hn with rfl | rfl | rfl
    · exact checked.1
    · exact checked.2.1
    · exact checked.2.2
  simp only [checkedLevel, Bool.and_eq_true, List.all_eq_true] at hc
  choose s σ hs hline using fun l => classify_line n (k l) (d l) (p l) (hp l) (π l) (hd l)
  have coversites : ∀ x ∈ Finset.univ.image (@site n), ∃ l, x ∈ points (s l) (σ l) := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,hl⟩ := cover _ (site_sum z)
    exact ⟨l,hline l _ hl⟩
  apply checkCut_sound hc.2
  intro u hu
  obtain ⟨hm,hcap⟩ := verify_sound (hc.1 u hu)
  rw [total_on_sites] at hm
  rw [← sum_cost]
  refine hm.trans ((covered_weight _ _ _ coversites).trans ?_)
  apply Finset.sum_le_sum
  intro l _
  rw [row_on_line, ← hs l]
  exact hcap (s l)

end Shift13Cut



end Problem
