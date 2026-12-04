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
    have h₁ : (∫ z, f (t n) z + f (-t n) z - 2*f 0 z ∂μ) =
        (∫ z, f (t n) z + f (-t n) z ∂μ) - (∫ z, 2*f 0 z ∂μ) :=
      integral_sub ha hb'
    have h₂ : (∫ z, f (t n) z + f (-t n) z ∂μ) =
        (∫ z, f (t n) z ∂μ) + (∫ z, f (-t n) z ∂μ) := integral_add (hf _) (hf _)
    have h₃ : (∫ z, 2*f 0 z ∂μ) = 2*(∫ z, f 0 z ∂μ) := integral_const_mul _ _
    simp only [Q, integral_div, h₁, h₂, h₃]
  simpa only [he] using hh

private theorem edgeTilt_int4 (a b A B C D : ℝ) (i j k l : ℕ) :
    (∫ x in a..b, A*x^i+B*x^j+C*x^k+D*x^l) =
      A*((b^(i+1)-a^(i+1))/((i:ℝ)+1)) + B*((b^(j+1)-a^(j+1))/((j:ℝ)+1)) +
      C*((b^(k+1)-a^(k+1))/((k:ℝ)+1)) + D*((b^(l+1)-a^(l+1))/((l:ℝ)+1)) := by
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow,
     Nat.cast_add, Nat.cast_one]

theorem edgeTilt_triangle_integral :
    4*(∫ s in (0:ℝ)..1/2, ∫ d in -(s/2)..s/2,
      ((s+2*d)*(s-2*d)*(1-2*s))^3) = 1/184800 := by
  have subint (s : ℝ) : (∫ d in -(s/2)..s/2, ((s+2*d)*(s-2*d)*(1-2*s))^3) =
      (16/35)*s^7*(1-2*s)^3 := by
    calc
      _ = ∫ d in -(s/2)..s/2, ((1-2*s)^3*s^6)*d^0 +
          (-12*(1-2*s)^3*s^4)*d^2 + (48*(1-2*s)^3*s^2)*d^4 +
          (-64*(1-2*s)^3)*d^6 := by
            apply intervalIntegral.integral_congr
            intro d hd
            ring
      _ = _ := by rw [edgeTilt_int4]; norm_num <;> ring
  have expn (s : ℝ) : (16/35)*s^7*(1-2*s)^3 =
      (16/35)*s^7 + (-96/35)*s^8 + (192/35)*s^9 + (-128/35)*s^10 := by ring
  simp only [subint, expn, edgeTilt_int4]
  norm_num

theorem edgeTilt_slice_second_zero (s : ℝ) :
    (∫ d in -(s/2)..s/2, (1-2*s)^3*(-24*s^4+576*s^2*d^2-1920*d^4)) = 0 := by
  calc
    _ = ∫ d in -(s/2)..s/2, (-24*(1-2*s)^3*s^4)*d^0 +
        (576*(1-2*s)^3*s^2)*d^2 + (-1920*(1-2*s)^3)*d^4 + 0*d^0 := by
          apply intervalIntegral.integral_congr
          intro d hd
          ring
    _ = _ := by rw [edgeTilt_int4]; norm_num <;> ring

-- No conditional axial second moment depending only on the height s
-- can pass even the tilt parallel to the opposite edge.
theorem edgeTilt_reject_slice_only (M : ℝ → ℝ) :
    ¬ ((∫ s in (0:ℝ)..1/2, ∫ d in -(s/2)..s/2,
          M s*((1-2*s)^3*(-24*s^4+576*s^2*d^2-1920*d^4))) ≤
       -(∫ s in (0:ℝ)..1/2, ∫ d in -(s/2)..s/2, ((s+2*d)*(s-2*d)*(1-2*s))^3)) := by
  have hz (s : ℝ) : (∫ d in -(s/2)..s/2,
      M s*((1-2*s)^3*(-24*s^4+576*s^2*d^2-1920*d^4))) = 0 := by
    rw [intervalIntegral.integral_const_mul, edgeTilt_slice_second_zero, mul_zero]
  intro h
  simp only [hz, intervalIntegral.integral_zero] at h
  linarith only [h, edgeTilt_triangle_integral]



end Problem
