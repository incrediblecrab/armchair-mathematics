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


noncomputable def shadowCoords (n d : Space) (S : Set Space) : Set (ℝ × ℝ) :=
  (fun z : Space => (inner ℝ n z, inner ℝ d z)) '' S

lemma shadowCoords_compact {K : Set Space} (hK : IsCompact K) (n d : Space) :
    IsCompact (shadowCoords n d K) := by
  exact hK.image (by fun_prop)

lemma shadowCoords_convex {K : Set Space} (hK : Convex ℝ K) (n d : Space) :
    Convex ℝ (shadowCoords n d K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  ext <;> simp [inner_add_right, real_inner_smul_right, smul_eq_mul]

lemma projection_base_point (c : Cylinder) {b : Space} (hb : b ∈ c.base) (r : ℝ) :
    projection c.axis (b + r • c.axis) = b := by
  simp [projection, inner_add_right, real_inner_smul_right, c.perpendicular b hb,
    real_inner_self_eq_norm_sq, c.unit_axis]

lemma coplanar_section_cover {K : Set Space} {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (n : Space) (d : Fin m → Space)
    (hn : ∀ i, inner ℝ n (c i).axis = 0) (hd : ∀ i, inner ℝ (d i) (c i).axis = 0)
    {t : ℝ} {z : Space} (hz : z ∈ K) (ht : inner ℝ n z = t) :
    ∃ i, inner ℝ (d i) z ∈ Prod.mk t ⁻¹'
      shadowCoords n (d i) ((c i).base ∩ projection (c i).axis '' K) := by
  obtain ⟨i, b, hb, r, hzr⟩ := hc z hz
  have hp : projection (c i).axis z = b := hzr ▸ projection_base_point (c i) hb r
  refine ⟨i, b, ⟨hb, ⟨z, hz, hp⟩⟩, ?_⟩
  rw [← ht, hzr]
  simp [inner_add_right, real_inner_smul_right, hn, hd]

lemma shadowCoords_projection {n d u : Space}
    (hn : inner ℝ n u = 0) (hd : inner ℝ d u = 0) (S : Set Space) :
    shadowCoords n d (projection u '' S) = shadowCoords n d S := by
  unfold shadowCoords
  rw [Set.image_image]
  congr 1
  funext z
  simp [Function.comp_def, projection, inner_sub_right, real_inner_smul_right, hn, hd]

example : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) := by exact?

example : MeasurePreserving
    (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) := by exact?

example : MeasurableEmbedding
    (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) := by exact?

#check MeasurePreserving.measure_image_emb
#check EuclideanSpace.euclideanHausdorffMeasure_eq_volume



end Problem
