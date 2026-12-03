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


open scoped ENNReal Interval
open intervalIntegral

def edgeFlip (b : Bool) (s x : ℝ) : ℝ := if b then s - x else x

theorem edgeFlip_preserving (b : Bool) (s : ℝ) :
    MeasurePreserving (edgeFlip b s) volume volume := by
  cases b with
  | false => exact MeasurePreserving.id volume
  | true => exact Measure.measurePreserving_sub_left volume s

def edgeRead (f g : Bool) (s : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  Prod.map (edgeFlip f s) (edgeFlip g (1 - s))

theorem edgeRead_preserving (f g : Bool) (s : ℝ) :
    MeasurePreserving (edgeRead f g s) (volume.prod volume) (volume.prod volume) :=
  (edgeFlip_preserving f s).prod (edgeFlip_preserving g (1 - s))

def edgeSlice (s : ℝ) : Set (ℝ × ℝ) := Icc 0 s ×ˢ Icc 0 (1 - s)

theorem edgeSlice_measure (s : ℝ) :
    (volume.prod volume) (edgeSlice s) = ENNReal.ofReal s * ENNReal.ofReal (1 - s) := by
  simp only [edgeSlice, Measure.prod_prod, Real.volume_Icc, sub_zero]

noncomputable def edgeMiss {m : ℕ} (f g : Fin m → Bool)
    (B : Fin m → Set (ℝ × ℝ)) (s : ℝ) : ℝ≥0∞ :=
  (volume.prod volume) ((edgeSlice s) \ ⋃ i, edgeRead (f i) (g i) s ⁻¹' B i)

theorem crossing_edge_slice_loss {m : ℕ} (f g : Fin m → Bool)
    (B : Fin m → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i)) (s : ℝ) :
    ENNReal.ofReal s * ENNReal.ofReal (1 - s) ≤
      edgeMiss f g B s + ∑ i, (volume.prod volume) (B i) := by
  classical
  let U := ⋃ i, edgeRead (f i) (g i) s ⁻¹' B i
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  have hU : μ U ≤ ∑ i, μ (B i) := by
    calc
      _ ≤ ∑' i, μ (edgeRead (f i) (g i) s ⁻¹' B i) := measure_iUnion_le _
      _ = ∑ i, μ (B i) := by
        rw [tsum_fintype]
        apply Finset.sum_congr rfl
        intro i _
        exact (edgeRead_preserving (f i) (g i) s).measure_preimage (hB i).nullMeasurableSet
  rw [← edgeSlice_measure]
  change μ (edgeSlice s) ≤ μ ((edgeSlice s) \ U) + ∑ i, μ (B i)
  calc
    _ ≤ μ (((edgeSlice s) \ U) ∪ U) := by
      apply measure_mono
      intro z hz
      by_cases h : z ∈ U
      · exact Or.inr h
      · exact Or.inl ⟨hz, h⟩
    _ ≤ μ ((edgeSlice s) \ U) + μ U := measure_union_le _ _
    _ ≤ _ := add_le_add le_rfl hU

theorem crossing_edges_cover_half {m : ℕ} (f g : Fin m → Bool)
    (B : Fin m → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a + b + c + d = 1 →
      ∃ i, ((if f i then b else a), (if g i then d else c)) ∈ B i) :
    ENNReal.ofReal (1 / 4 : ℝ) ≤ ∑ i, (volume.prod volume) (B i) := by
  have hsub : edgeSlice (1/2) ⊆ ⋃ i, edgeRead (f i) (g i) (1/2) ⁻¹' B i := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change 0 ≤ x ∧ x ≤ 1 / 2 at hx
    change 0 ≤ y ∧ y ≤ 1 - 1 / 2 at hy
    obtain ⟨i, hi⟩ := hcover x (1/2-x) y (1-1/2-y) hx.1 (by linarith [hx.2])
      hy.1 (by linarith [hy.2]) (by ring)
    exact mem_iUnion.mpr ⟨i, hi⟩
  have h := crossing_edge_slice_loss f g B hB (1/2)
  rw [edgeMiss, Set.sdiff_eq_empty.mpr hsub, measure_empty, zero_add,
    ← ENNReal.ofReal_mul (by norm_num)] at h
  convert h using 2 <;> norm_num

theorem crossing_edge_missing_profile {m : ℕ} (f g : Fin m → Bool)
    (B : Fin m → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) (1/2)) (hs : s ∈ Icc (1/2-r) (1/2+r))
    (hcost : ∑ i, (volume.prod volume) (B i) ≤ ENNReal.ofReal (1/4 - r^2)) :
    ENNReal.ofReal (r^2 - (s-1/2)^2) ≤ edgeMiss f g B s := by
  have hs₀ : 0 ≤ s := by linarith [hr.2, hs.1]
  have hgap : 0 ≤ r^2 - (s-1/2)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]
  have hc : 0 ≤ 1/4 - r^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2)
      (show 0 ≤ 1/2 + r by linarith [hr.1])]
  have h := (crossing_edge_slice_loss f g B hB s).trans (add_le_add le_rfl hcost)
  rw [← ENNReal.ofReal_mul hs₀,
    show s*(1-s) = (r^2 - (s-1/2)^2) + (1/4-r^2) by ring,
    ENNReal.ofReal_add hgap hc] at h
  first
  | exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h
  | exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h
  | have hf : edgeMiss f g B s ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (measure_mono Set.sdiff_subset)
      rw [edgeSlice_measure]
      finiteness
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top⟩) h
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hf ENNReal.ofReal_ne_top] at hk
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hf).mp (by linarith)

theorem crossing_edge_missing_volume {m : ℕ} (f g : Fin m → Bool)
    (B : Fin m → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1/2))
    (hcost : ∑ i, (volume.prod volume) (B i) ≤ ENNReal.ofReal (1/4 - r^2)) :
    ENNReal.ofReal (4/3 * r^3) ≤
      ∫⁻ s in Ioc (1/2-r) (1/2+r), edgeMiss f g B s := by
  let a : ℝ := 1/2-r
  let b : ℝ := 1/2+r
  have hab : a ≤ b := by dsimp only [a,b]; linarith [hr.1]
  have hi : IntervalIntegrable (fun s : ℝ => r^2 - (s-1/2)^2) volume a b :=
    (show Continuous (fun s : ℝ => r^2 - (s-1/2)^2) by fun_prop).intervalIntegrable a b
  have hval : (∫ s in a..b, r^2 - (s-1/2)^2) = 4/3*r^3 := by
    have hi₀ : IntervalIntegrable (fun _ : ℝ => r^2-1/4) volume a b :=
      continuous_const.intervalIntegrable a b
    have hi₁ : IntervalIntegrable (fun s : ℝ => s) volume a b :=
      continuous_id.intervalIntegrable a b
    have hi₂ : IntervalIntegrable (fun s : ℝ => s^2) volume a b :=
      (show Continuous (fun s : ℝ => s^2) by fun_prop).intervalIntegrable a b
    have hi₃ : IntervalIntegrable (fun s : ℝ => s-s^2) volume a b := hi₁.sub hi₂
    calc
      _ = ∫ s in a..b, (r^2-1/4) + (s-s^2) := by
        apply intervalIntegral.integral_congr
        intro s _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add hi₀ hi₃, intervalIntegral.integral_sub hi₁ hi₂,
          intervalIntegral.integral_const, integral_id, integral_pow]
        simp only [smul_eq_mul, a, b]
        ring
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ioc a b :=
    ae_restrict_mem measurableSet_Ioc
  have hpos : ∀ᵐ s ∂(volume.restrict (Ioc a b)), 0 ≤ r^2 - (s-1/2)^2 := by
    filter_upwards [hmem] with s hs
    change 1/2-r < s ∧ s ≤ 1/2+r at hs
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2)]
  have hion : IntegrableOn (fun s : ℝ => r^2 - (s-1/2)^2) (Ioc a b) volume := by
    first | exact hi.1 | exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi
  change ENNReal.ofReal (4/3 * r^3) ≤ ∫⁻ s in Ioc a b, edgeMiss f g B s
  rw [← hval, intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hion hpos]
  apply lintegral_mono_ae
  filter_upwards [hmem] with s hs
  exact crossing_edge_missing_profile f g B hB hr ⟨hs.1.le, hs.2⟩ hcost



end Problem
