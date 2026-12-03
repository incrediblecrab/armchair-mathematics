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


open scoped Pointwise InnerProductSpace
noncomputable section

def edgeAxisIso (c : Cylinder) : ℝ ≃ₗᵢ[ℝ] ↥(ℝ ∙ c.axis) := by
  let f : ℝ →ₗᵢ[ℝ] ↥(ℝ ∙ c.axis) :=
    { toFun := fun t => ⟨t • c.axis, Submodule.mem_span_singleton.mpr ⟨t, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (add_smul a b c.axis)
      map_smul' := fun a b => Subtype.ext (mul_smul a b c.axis)
      norm_map' := fun t => by
        change ‖t • c.axis‖ = ‖t‖
        rw [norm_smul, c.unit_axis, mul_one] }
  apply LinearIsometryEquiv.ofSurjective f
  rintro ⟨x, hx⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨t, Subtype.ext ht⟩

abbrev edgePlane (c : Cylinder) := (ℝ ∙ c.axis)ᗮ

theorem edge_slice_preserving (c : Cylinder) :
    MeasurePreserving (fun q : ↥(edgePlane c) × ℝ => q.2 • c.axis + (q.1 : Space))
      (volume.prod volume) volume := by
  let A := ℝ ∙ c.axis
  let g := A.orthogonalDecomposition.symm ∘ WithLp.toLp 2 ∘
    Prod.map (edgeAxisIso c) (id : Aᗮ → Aᗮ) ∘ Prod.swap
  have he : (fun q : ↥(edgePlane c) × ℝ => q.2 • c.axis + (q.1 : Space)) = g := by
    funext q
    change _ = A.orthogonalDecomposition.symm _
    rw [Submodule.orthogonalDecomposition_symm_apply]
    rfl
  rw [he]
  exact A.orthogonalDecomposition.symm.measurePreserving.comp
    ((WithLp.volume_preserving_toLp A Aᗮ).comp
      (((edgeAxisIso c).measurePreserving.prod (MeasurePreserving.id _)).comp
        Measure.measurePreserving_swap))

theorem edge_base_volume (c : Cylinder) :
    volume (((↑) : edgePlane c → Space) ⁻¹' c.base) =
        Measure.euclideanHausdorffMeasure 2 c.base := by
  have hdim := (ℝ ∙ c.axis).finrank_add_finrank_orthogonal
  have hne : c.axis ≠ 0 := by
    intro he
    simpa [he] using c.unit_axis
  rw [finrank_span_singleton hne, finrank_euclideanSpace] at hdim
  have h₂ : Module.finrank ℝ ↥(edgePlane c) = 2 := by
    change Module.finrank ℝ ↥((ℝ ∙ c.axis)ᗮ) = 2
    simp only [Fintype.card_fin] at hdim
    omega
  let s := ((↑) : edgePlane c → Space) ⁻¹' c.base
  have himg : ((↑) : edgePlane c → Space) '' s = c.base := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (c.perpendicular x hx)⟩,
        hx, rfl⟩
  have he : Isometry ((↑) : edgePlane c → Space) := fun _ _ => rfl
  change volume s = _
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, h₂, ← himg]
  simp only [Measure.euclideanHausdorffMeasure, Measure.smul_apply,
    he.hausdorffMeasure_image (d := (2 : ℝ)) (Or.inl (by norm_num)) s]

theorem edge_projection_translate (c : Cylinder) (x : Space)
    (hx : inner ℝ c.axis x = 0) (t : ℝ) :
    projection c.axis (t • c.axis + x) = x := by
  simp [projection, inner_add_right, inner_smul_right, hx, c.unit_axis]

theorem edge_carrier_eq (c : Cylinder) :
    c.carrier = projection c.axis ⁻¹' c.base := by
  ext x
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    change projection c.axis (b + r • c.axis) ∈ c.base
    rwa [add_comm, edge_projection_translate c b (c.perpendicular b hb)]
  · intro hx
    refine ⟨projection c.axis x, hx, inner ℝ c.axis x, ?_⟩
    simp [projection]

theorem edge_carrier_measurable (c : Cylinder) : MeasurableSet c.carrier := by
  rw [edge_carrier_eq]
  apply c.measurable.preimage
  unfold projection
  fun_prop

theorem edge_slice_volume (c : Cylinder) {S : Set Space} (hS : MeasurableSet S) :
    volume (S ∩ c.carrier) =
      ∫⁻ y : edgePlane c in ((↑) : edgePlane c → Space) ⁻¹' c.base,
        volume ((fun t : ℝ => t • c.axis + (y : Space)) ⁻¹' S) := by
  let f := fun q : ↥(edgePlane c) × ℝ => q.2 • c.axis + (q.1 : Space)
  have hm : MeasurePreserving f (volume.prod volume) volume := edge_slice_preserving c
  have H := hS.inter (edge_carrier_measurable c)
  rw [← hm.measure_preimage H.nullMeasurableSet, Measure.prod_apply (H.preimage hm.measurable),
    ← lintegral_indicator (c.measurable.preimage measurable_subtype_coe)]
  apply lintegral_congr
  intro y
  have hy₀ : inner ℝ c.axis (y : Space) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  by_cases hy : (y : Space) ∈ c.base
  · rw [Set.indicator_of_mem (show y ∈ ((↑) : edgePlane c → Space) ⁻¹' c.base from hy)]
    congr 1
    ext t
    change (_ ∈ S ∧ t • c.axis + (y : Space) ∈ c.carrier) ↔ _
    simp [edge_carrier_eq, edge_projection_translate c _ hy₀, hy, f]
  · rw [Set.indicator_of_notMem (show y ∉ ((↑) : edgePlane c → Space) ⁻¹' c.base from hy)]
    apply measure_mono_null (t := (∅ : Set ℝ)) _ measure_empty
    intro t ht
    have Ht : t • c.axis + (y : Space) ∈ c.carrier := ht.2
    rw [edge_carrier_eq] at Ht
    exact (hy (by simpa [edge_projection_translate c _ hy₀] using Ht)).elim

theorem edge_two_set_capacity (c : Cylinder) {S T : Set Space} {d : ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hline : ∀ x : Space, volume ((fun t : ℝ => t • c.axis + x) ⁻¹' S) +
      volume ((fun t : ℝ => t • c.axis + x) ⁻¹' T) ≤ ENNReal.ofReal d) :
    volume (S ∩ c.carrier) + volume (T ∩ c.carrier) ≤
      ENNReal.ofReal d * Measure.euclideanHausdorffMeasure 2 c.base := by
  rw [edge_slice_volume c hS, edge_slice_volume c hT, ← edge_base_volume,
    ← setLIntegral_const]
  exact (le_lintegral_add _ _).trans (lintegral_mono fun y => hline y)

set_option pp.explicit true in
#check LinearIsometryEquiv.measurePreserving
#check EuclideanSpace.volume_eq
#check PiLp.volume_preserving_toLp
#check MeasureTheory.measure_mono_null
#check ENNReal.toReal_sum
#check Finset.mul_sum
#check isClosed_iInter
#check setOf_forall
end



end Problem
