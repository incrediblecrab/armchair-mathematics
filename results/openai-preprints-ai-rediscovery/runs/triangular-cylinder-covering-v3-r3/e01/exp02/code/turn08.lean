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

def edgeFlip (b : Bool) (s x : ℝ) : ℝ := if b then s - x else x

theorem edgeFlip_preserving (b : Bool) (s : ℝ) :
    MeasurePreserving (edgeFlip b s) volume volume := by
  cases b with
  | false => exact MeasurePreserving.id volume
  | true =>
    change MeasurePreserving (fun x : ℝ => s - x) volume volume
    exact?

#check MeasurePreserving.prod
#check MeasurePreserving.prodMap
#check MeasurePreserving.measure_preimage
#check Measure.prod_prod
#check Real.volume_Icc
#check measure_iUnion_le
#check measure_union_le
#check ENNReal.ofReal_mul

def edgeRead (f g : Bool) (s : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  Prod.map (edgeFlip f s) (edgeFlip g (1 - s))

theorem edgeRead_preserving (f g : Bool) (s : ℝ) :
    MeasurePreserving (edgeRead f g s) (volume.prod volume) (volume.prod volume) := by
  unfold edgeRead
  first
  | exact (edgeFlip_preserving f s).prod (edgeFlip_preserving g (1 - s))
  | exact (edgeFlip_preserving f s).prodMap (edgeFlip_preserving g (1 - s))

def edgeSlice (s : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 s ×ˢ Icc 0 (1 - s)

theorem edgeSlice_measure (s : ℝ) :
    (volume.prod volume) (edgeSlice s) = ENNReal.ofReal s * ENNReal.ofReal (1 - s) := by
  simp [edgeSlice, Measure.prod_prod, Real.volume_Icc]

/-- On the tetrahedral slice `a+b=s`, `c+d=1-s`, each crossing-edge cylinder
reads one coordinate of each pair. The areas below use the same barycentric
coordinate units for every base (the full shadow has area `1/2`). -/
theorem crossing_edge_slice_loss {m : ℕ} (f g : Fin m → Bool)
    (B : Fin m → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i)) (s : ℝ) :
    ENNReal.ofReal s * ENNReal.ofReal (1 - s) ≤
      (volume.prod volume) ((edgeSlice s) \ ⋃ i, edgeRead (f i) (g i) s ⁻¹' B i) +
        ∑ i, (volume.prod volume) (B i) := by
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
    _ ≤ _ := add_le_add_left hU _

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
  rw [Set.diff_eq_empty.mpr hsub, measure_empty, zero_add, ← ENNReal.ofReal_mul (by norm_num)] at h
  convert h using 2 <;> norm_num



end Problem
