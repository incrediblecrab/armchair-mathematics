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
open Set MeasureTheory

abbrev MedianE := EuclideanSpace ℝ (Fin 2)

theorem median_chart_exists (u : Space) (hu : ‖u‖ = 1) :
    ∃ e : MedianE →ₗᵢ[ℝ] Space, Set.range e = {z | inner ℝ u z = 0} := by
  let W := (ℝ ∙ u)ᗮ
  haveI : Fact (Module.finrank ℝ Space = 2+1) := ⟨by simp [Space]⟩
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have hd : Module.finrank ℝ W = 2 := Submodule.finrank_orthogonal_span_singleton hn
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hd)
  let e : MedianE →ₗᵢ[ℝ] Space := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨e, ?_⟩
  ext z
  change (∃ x : MedianE, ((b.repr.symm x : W) : Space) = z) ↔ inner ℝ u z = 0
  constructor
  · rintro ⟨x, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm x).property
  · intro h
    let w : W := ⟨z, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h⟩
    exact ⟨b.repr w, by simp [w]⟩

noncomputable def medDet (u v w : Space) : ℝ :=
  Matrix.det (fun i : Fin 3 => ((![u,v,w] : Fin 3 → Space) i).ofLp)

theorem median_det_expand (u v w : Space) :
    medDet u v w =
      u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
      u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 :=
  Matrix.det_fin_three (fun i : Fin 3 => ((![u,v,w] : Fin 3 → Space) i).ofLp)

theorem median_chart_det (u : Space) (hu : ‖u‖ = 1)
    (e : MedianE →ₗᵢ[ℝ] Space) (a b : MedianE)
    (ha : inner ℝ u (e a) = 0) (hb : inner ℝ u (e b) = 0) :
    |medDet u (e a) (e b)| = |a 0 * b 1 - a 1 * b 0| := by
  let r : Fin 3 → Space := ![u,e a,e b]
  let R : Matrix (Fin 3) (Fin 3) ℝ := fun i => (r i).ofLp
  have gram (i j : Fin 3) : (R * R.transpose) i j = inner ℝ (r j) (r i) := by
    rw [Matrix.mul_apply]
    change (∑ k : Fin 3, (r i) k * (r j) k) = _
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h := Matrix.det_mul R R.transpose
  rw [Matrix.det_transpose, Matrix.det_fin_three (R * R.transpose)] at h
  simp only [gram] at h
  simp [r, ha, hb, e.inner_map_map, hu] at h
  have ns (z : MedianE) : ‖z‖^2 = z 0 * z 0 + z 1 * z 1 := by
    calc
      _ = inner ℝ z z := (real_inner_self_eq_norm_sq z).symm
      _ = _ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two]
  rw [ns a, ns b] at h
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h
  have hsq : R.det ^ 2 = (a 0 * b 1 - a 1 * b 0)^2 := by nlinarith only [h]
  change |R.det| = _
  simpa only [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq

theorem median_project_det (u v w : Space) :
    medDet u (projection u v) (projection u w) = medDet u v w := by
  simp only [median_det_expand, projection, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem median_parameter_volume (S : Set VoxelPlane) :
    volume (WithLp.toLp 2 '' S : Set MedianE) = volume S := by
  have he : (WithLp.toLp 2 '' S : Set MedianE) = WithLp.ofLp ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨x.ofLp,hx,rfl⟩
  rw [he]
  exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_emb
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.measurableEmbedding S

theorem median_projected_sheet_area (u o v w : Space) (hu : ‖u‖ = 1)
    (S : Set VoxelPlane) :
    Measure.euclideanHausdorffMeasure 2
      ((fun p : VoxelPlane => projection u (o + p 0 • v + p 1 • w)) '' S) =
      ENNReal.ofReal |medDet u v w| * volume S := by
  obtain ⟨e,he⟩ := median_chart_exists u hu
  have hp (z : Space) : inner ℝ u (projection u z) = 0 := by
    simp [projection, inner_sub_right, inner_smul_right, hu]
  have lift (z : Space) : ∃ a, e a = projection u z := by
    change projection u z ∈ Set.range e
    rw [he]
    exact hp z
  obtain ⟨c,hc⟩ := lift o
  obtain ⟨a,ha⟩ := lift v
  obtain ⟨b,hb⟩ := lift w
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a 0,b 0;a 1,b 1]
  have hlin (p : VoxelPlane) : WithLp.toLp 2 (M.toLin' p) = p 0 • a + p 1 • b := by
    ext i
    fin_cases i <;>
      simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        PiLp.add_apply, PiLp.smul_apply] <;> ring
  let g : MedianE → Space := fun x => e (c + x)
  have hg : Isometry g := e.isometry.comp (isometry_add_left c)
  have hfun : (fun p : VoxelPlane => projection u (o + p 0 • v + p 1 • w)) =
      g ∘ WithLp.toLp 2 ∘ M.toLin' := by
    funext p
    change _ = e (c + WithLp.toLp 2 (M.toLin' p))
    rw [hlin, map_add, map_add, map_smul, map_smul, hc, ha, hb]
    simp [projection, inner_add_right, inner_smul_right, add_smul, mul_smul] <;> module
  have hd := median_chart_det u hu e a b (ha ▸ hp v) (hb ▸ hp w)
  rw [ha,hb,median_project_det] at hd
  rw [hfun, Set.image_comp, Set.image_comp, hg.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, median_parameter_volume,
    Measure.addHaar_image_linearMap, ← LinearMap.det_toMatrix']
  simp [M, Matrix.det_fin_two, hd, mul_comm]

def medianSorted : Set VoxelPlane := {p | 0 ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ 1}

theorem median_sorted_size : (1 : ℝ≥0∞) ≤ 2 * volume medianSorted := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
  have hM (p : VoxelPlane) : M.toLin' p = ![p 1,p 0] := by
    funext j
    fin_cases j <;> simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd : LinearMap.det M.toLin' = -1 := by
    rw [← LinearMap.det_toMatrix']; norm_num [M,Matrix.det_fin_two]
  have hu : Icc (0 : VoxelPlane) 1 ⊆ medianSorted ∪ (M.toLin' ⁻¹' medianSorted) := by
    intro p hp
    rcases le_total (p 0) (p 1) with h | h
    · exact Or.inl ⟨hp.1 0,h,hp.2 1⟩
    · right
      change M.toLin' p ∈ medianSorted
      rw [hM]
      exact ⟨hp.1 1,h,hp.2 0⟩
  calc
    (1 : ℝ≥0∞) = volume (Icc (0 : VoxelPlane) 1) := by simp [Real.volume_Icc_pi]
    _ ≤ _ := measure_mono hu
    _ ≤ _ := measure_union_le _ _
    _ = _ := by
      rw [Measure.addHaar_preimage_linearMap volume (by norm_num [hd]), hd]
      norm_num [two_mul]

theorem median_triangle_cover {m : ℕ} (c : Fin m → Cylinder)
    (K : Set Space) (hcov : Covers K c) (o v w : Space)
    (hs : ∀ p ∈ medianSorted, o + p 0 • v + p 1 • w ∈ K) (L : ℝ) (hpos : 0 ≤ L)
    (hL : ∀ i, L ≤ |medDet (c i).axis v w|) : L / 2 ≤ totalArea c := by
  let f := fun p : VoxelPlane => o + p 0 • v + p 1 • w
  let U := fun i : Fin m => {p ∈ medianSorted | f p ∈ (c i).carrier}
  have hU : medianSorted ⊆ ⋃ i, U i := by
    intro p hp
    obtain ⟨i,hi⟩ := hcov _ (hs p hp)
    exact Set.mem_iUnion.mpr ⟨i,hp,hi⟩
  have hi (i : Fin m) : (fun p => projection (c i).axis (f p)) '' U i ⊆ (c i).base := by
    rintro z ⟨p,hp,rfl⟩
    obtain ⟨b,hb,r,hr⟩ := hp.2
    change projection (c i).axis (f p) ∈ (c i).base
    rw [projection,hr]
    simpa [inner_add_right,inner_smul_right,(c i).perpendicular b hb,
      real_inner_self_eq_norm_sq,(c i).unit_axis] using hb
  let B := fun i : Fin m => Measure.euclideanHausdorffMeasure 2 (c i).base
  have hb (i : Fin m) : ENNReal.ofReal L * volume (U i) ≤ B i := by
    calc
      _ ≤ ENNReal.ofReal |medDet (c i).axis v w| * volume (U i) := by
        gcongr; exact hL i
      _ = _ := (median_projected_sheet_area (c i).axis o v w (c i).unit_axis (U i)).symm
      _ ≤ _ := measure_mono (hi i)
  have hm : volume medianSorted ≤ ∑ i, volume (U i) :=
    (measure_mono hU).trans (measure_iUnion_fintype_le volume U)
  have hsum : ENNReal.ofReal L * volume medianSorted ≤ ∑ i, B i := by
    calc
      _ ≤ ENNReal.ofReal L * (∑ i, volume (U i)) := by gcongr
      _ = _ := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hb i)
  have h : ENNReal.ofReal L ≤ 2 * ∑ i, B i := calc
    _ = ENNReal.ofReal L * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal L * (2 * volume medianSorted) := by gcongr; exact median_sorted_size
    _ = 2 * (ENNReal.ofReal L * volume medianSorted) := by ac_rfl
    _ ≤ _ := by gcongr
  have hfin : ∀ i ∈ Finset.univ, B i ≠ ⊤ := fun i _ => (c i).finite_area
  have hf : (∑ i, B i) ≠ ⊤ := by
    first | exact ENNReal.sum_ne_top.mpr hfin | exact ENNReal.sum_ne_top hfin
          | exact ne_of_lt (ENNReal.sum_lt_top.mpr (fun i hi => (hfin i hi).lt_top))
  have hreal := ENNReal.toReal_mono
    (show 2 * ∑ i, B i ≠ ⊤ from ENNReal.mul_ne_top (by norm_num) hf) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum hfin, ENNReal.toReal_ofReal hpos] at hreal
  change L / 2 ≤ ∑ i, (B i).toReal
  norm_num at hreal
  linarith

theorem median_diameter_bound (X Y H : Space) (x y t D : ℝ)
    (hX : ‖X‖ ≤ D/2) (hY : ‖Y‖ ≤ D/2) (hH : ‖H‖ ≤ D)
    (hu : ‖x • X + y • Y + t • H‖ = 1) :
    1 ≤ D/2 * (|x| + |y| + 2*|t|) := by
  calc
    1 = _ := hu.symm
    _ ≤ (‖x • X‖ + ‖y • Y‖) + ‖t • H‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = |x| * ‖X‖ + |y| * ‖Y‖ + |t| * ‖H‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |x| * (D/2) + |y| * (D/2) + |t| * D := by gcongr
    _ = _ := by ring

noncomputable def medianV (X Y H : Space) (a b : ℝ) : Space :=
  (-a/2) • X + (-3*b/2) • Y + (1/2 : ℝ) • H

noncomputable def medianW (X Y H : Space) (a b : ℝ) : Space :=
  (3*a/2) • X + (b/2) • Y + (1/2 : ℝ) • H

theorem median_mix_det (X Y H : Space) (x y t a b : ℝ) :
    medDet (x • X + y • Y + t • H) (medianV X Y H a b) (medianW X Y H a b) =
      (-b*x + a*y + 2*a*b*t) * medDet X Y H := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i => ((![X,Y,H] : Fin 3 → Space) i).ofLp
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![x,y,t;-a/2,-3*b/2,1/2;3*a/2,b/2,1/2]
  have he : (fun i : Fin 3 => ((![x • X + y • Y + t • H,medianV X Y H a b,
      medianW X Y H a b] : Fin 3 → Space) i).ofLp) = M * A := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_three]
    fin_cases i <;> simp [M,A,medianV,medianW,PiLp.add_apply,PiLp.smul_apply]
  rw [medDet,he,Matrix.det_mul]
  change M.det * A.det = _ * A.det
  congr 1
  simp [M,Matrix.det_fin_three] <;> ring

set_option maxHeartbeats 4000000 in
theorem median_choose (x y t : ℝ) :
    ∃ a b : ℝ, |a| = 1 ∧ |b| = 1 ∧ |-b*x + a*y + 2*a*b*t| = |x| + |y| + 2*|t| := by
  rcases le_total 0 x with hx | hx <;>
    rcases le_total 0 y with hy | hy <;>
      rcases le_total 0 t with ht | ht
  case inl.inl.inl => refine ⟨-1,1,by norm_num,by norm_num,?_⟩
  case inl.inl.inr => refine ⟨1,-1,by norm_num,by norm_num,?_⟩
  case inl.inr.inl => refine ⟨-1,-1,by norm_num,by norm_num,?_⟩
  case inl.inr.inr => refine ⟨1,1,by norm_num,by norm_num,?_⟩
  case inr.inl.inl => refine ⟨1,1,by norm_num,by norm_num,?_⟩
  case inr.inl.inr => refine ⟨-1,-1,by norm_num,by norm_num,?_⟩
  case inr.inr.inl => refine ⟨1,-1,by norm_num,by norm_num,?_⟩
  case inr.inr.inr => refine ⟨-1,1,by norm_num,by norm_num,?_⟩
  all_goals simp only [abs_eq_max_neg, max_def]; split_ifs <;> linarith

theorem median_opposite_edges_cover {m : ℕ} (c : Fin m → Cylinder)
    (K : Set Space) (hcov : Covers K c) (O X Y H : Space)
    (hK : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → |x| ≤ 1-t → |y| ≤ t →
      O + x • X + y • Y + t • H ∈ K)
    (D : ℝ) (hD : 0 < D) (hX : ‖X‖ ≤ D/2) (hY : ‖Y‖ ≤ D/2) (hH : ‖H‖ ≤ D)
    (x y t : ℝ) (haxes : ∀ i, (∃ k : ℝ, (c i).axis = k • X) ∨
      (∃ k : ℝ, (c i).axis = k • Y) ∨
      (∃ k : ℝ, (c i).axis = k • (x • X + y • Y + t • H))) :
    |medDet X Y H| / D ≤ totalArea c := by
  obtain ⟨a,b,ha,hb,hsel⟩ := median_choose x y t
  let o := O + (-a) • X
  let v := medianV X Y H a b
  let w := medianW X Y H a b
  have hs (p : VoxelPlane) (hp : p ∈ medianSorted) : o + p 0 • v + p 1 • w ∈ K := by
    obtain ⟨hl,hm,hu⟩ := hp
    let tx := a * (-1 - p 0/2 + 3*p 1/2)
    let ty := b * (-3*p 0/2 + p 1/2)
    let tt := (p 0 + p 1)/2
    have hex : o + p 0 • v + p 1 • w = O + tx • X + ty • Y + tt • H := by
      dsimp only [o,v,w,medianV,medianW,tx,ty,tt]
      module
    rw [hex]
    apply hK
    · dsimp [tt]; linarith
    · dsimp [tt]; linarith
    · dsimp only [tx,tt]; rw [abs_mul,ha,one_mul,abs_le]
      constructor <;> linarith
    · dsimp only [ty,tt]; rw [abs_mul,hb,one_mul,abs_le]
      constructor <;> linarith
  have good (i : Fin m) (r s z : ℝ) (he : (c i).axis = r • X + s • Y + z • H)
      (hsign : |-b*r + a*s + 2*a*b*z| = |r| + |s| + 2*|z|) :
      2/D * |medDet X Y H| ≤ |medDet (c i).axis v w| := by
    have hn := (c i).unit_axis
    rw [he] at hn
    have hh := median_diameter_bound X Y H r s z D hX hY hH hn
    change _ ≤ |medDet (c i).axis (medianV X Y H a b) (medianW X Y H a b)|
    rw [he,median_mix_det,abs_mul,hsign]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (div_le_iff₀ hD).mpr
    linarith only [hh]
  calc
    |medDet X Y H| / D = (2/D * |medDet X Y H|)/2 := by ring
    _ ≤ totalArea c := by
      apply median_triangle_cover c K hcov o v w hs _ (by positivity)
      intro i
      rcases haxes i with ⟨k,hk⟩ | ⟨k,hk⟩ | ⟨k,hk⟩
      · apply good i k 0 0 (by simpa using hk)
        simp [abs_mul,hb]
      · apply good i 0 k 0 (by simpa using hk)
        simp [abs_mul,ha]
      · apply good i (k*x) (k*y) (k*t) (by simpa [smul_add,smul_smul] using hk)
        rw [show -b*(k*x) + a*(k*y) + 2*a*b*(k*t) =
          k*(-b*x + a*y + 2*a*b*t) by ring, abs_mul,hsel]
        simp only [abs_mul]
        ring



end Problem
