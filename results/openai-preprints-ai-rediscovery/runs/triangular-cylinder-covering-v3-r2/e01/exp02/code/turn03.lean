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


noncomputable def edgeTet (b : AffineBasis (Fin 4) ℝ Space) : Set Space :=
  convexHull ℝ (range b)

noncomputable def edgeCore (b : AffineBasis (Fin 4) ℝ Space) : Set Space :=
  {x ∈ edgeTet b | ∀ i, b.coord i x ≤ 1 / 2}

theorem edge_coord_step (f : Space →ᵃ[ℝ] ℝ) (x v w : Space) (t : ℝ) :
    f (t • (v - w) + x) = t * (f v - f w) + f x := by
  have h := f.linearMap_vsub v w
  change f.linear (v - w) = f v - f w at h
  change f ((t • (v - w)) +ᵥ x) = _
  rw [AffineMap.map_vadd, map_smul, h]
  rfl

theorem edgeTet_subset_core_union (b : AffineBasis (Fin 4) ℝ Space) :
    edgeTet b ⊆ edgeCore b ∪ ⋃ i, (fun x : Space => (2 : ℝ) • x - b i) ⁻¹' edgeTet b := by
  classical
  intro x hx
  by_cases hc : ∀ i, b.coord i x ≤ 1 / 2
  · exact Or.inl ⟨hx, hc⟩
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
    have hn : ∀ k, 0 ≤ b.coord k x := by
      simpa [edgeTet, b.convexHull_eq_nonneg_coord] using hx
    change (2 : ℝ) • x - b i ∈ convexHull ℝ (range b)
    rw [b.convexHull_eq_nonneg_coord]
    change ∀ j, 0 ≤ b.coord j ((2 : ℝ) • x - b i)
    intro j
    have H : (2 : ℝ) • x - b i = (1 : ℝ) • (x - b i) + x := by
      rw [two_smul, one_smul]
      abel
    rw [H, edge_coord_step, AffineBasis.coord_apply]
    split_ifs with h
    · subst j
      linarith
    · linarith [hn j]

theorem edgeTet_corner_volume (b : AffineBasis (Fin 4) ℝ Space) (i : Fin 4) :
    volume ((fun x : Space => (2 : ℝ) • x - b i) ⁻¹' edgeTet b) =
      ENNReal.ofReal (1 / 8) * volume (edgeTet b) := by
  change volume ((fun x : Space => (2 : ℝ) • x) ⁻¹'
    ((fun y : Space => y + -b i) ⁻¹' edgeTet b)) = _
  rw [Measure.addHaar_preimage_smul volume (by norm_num : (2 : ℝ) ≠ 0),
    measure_preimage_add_right]
  congr 2
  norm_num [Space]

theorem edgeTet_core_mass (b : AffineBasis (Fin 4) ℝ Space) :
    (volume (edgeTet b)).toReal / 2 ≤ (volume (edgeCore b)).toReal := by
  classical
  have ht : IsCompact (edgeTet b) := by
    unfold edgeTet
    have h := Set.finite_range b
    exact?
  have hT := ht.measure_lt_top (μ := volume)
  have hc : volume (edgeCore b) ≠ ⊤ :=
    ne_top_of_le_ne_top hT.ne (measure_mono (fun _ hx => hx.1))
  let C := fun i : Fin 4 => (fun x : Space => (2 : ℝ) • x - b i) ⁻¹' edgeTet b
  have h : volume (edgeTet b) ≤ volume (edgeCore b) + ∑ i, volume (C i) :=
    (measure_mono (edgeTet_subset_core_union b)).trans
      ((measure_union_le _ _).trans (add_le_add_left (measure_iUnion_fintype_le volume C) _))
  simp only [C, edgeTet_corner_volume, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have hfinite : ENNReal.ofReal (1 / 8) * volume (edgeTet b) ≠ ⊤ := by finiteness
  have hfour : 4 * (ENNReal.ofReal (1 / 8) * volume (edgeTet b)) ≠ ⊤ := by finiteness
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc, hfour⟩) h
  rw [ENNReal.toReal_add hc hfour] at hr
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal] at hr
  linarith

example (p : Submodule ℝ Space) :
    Measure.euclideanHausdorffMeasure (Module.finrank ℝ p) = (volume : Measure p) := by
  exact?

example (p : Submodule ℝ Space) (s : Set p) :
    Measure.euclideanHausdorffMeasure 2 (((↑) : p → Space) '' s) =
      Measure.euclideanHausdorffMeasure 2 s := by
  have h : Isometry ((↑) : p → Space) := by exact?
  exact?

example (p : Submodule ℝ Space) :
    MeasurePreserving (WithLp.ofLp : WithLp 2 (p × ℝ) → p × ℝ) volume
      (volume.prod volume) := by
  exact?



end Problem
