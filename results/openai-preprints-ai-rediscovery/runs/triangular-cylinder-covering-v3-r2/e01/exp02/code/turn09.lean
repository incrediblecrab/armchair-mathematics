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


open scoped Pointwise InnerProductSpace Topology
noncomputable section

def edgeTet (b : AffineBasis (Fin 4) ℝ Space) : Set Space :=
  convexHull ℝ (range b)

/-- Expand about vertex `i`. The layer added beyond the opposite face
contains an interval of length `h*d` over every point of the edge shadow. -/
def edgeExpansion (b : AffineBasis (Fin 4) ℝ Space) (i : Fin 4) (h : ℝ) : Set Space :=
  (fun x : Space => (1 + h)⁻¹ • (x + h • b i)) ⁻¹' edgeTet b

theorem edge_coord_step (f : Space →ᵃ[ℝ] ℝ) (x v w : Space) (t : ℝ) :
    f (t • (v - w) + x) = t * (f v - f w) + f x := by
  have H := f.linearMap_vsub v w
  change f.linear (v - w) = f v - f w at H
  change f ((t • (v - w)) +ᵥ x) = _
  rw [AffineMap.map_vadd, map_smul, H]
  rfl

theorem edgeExpansion_mem (b : AffineBasis (Fin 4) ℝ Space) (i : Fin 4)
    {h : ℝ} (hh : 0 < h) (x : Space)
    (hx : ∀ k, 0 ≤ b.coord k x + h * b.coord k (b i)) :
    x ∈ edgeExpansion b i h := by
  have hp : 0 < 1 + h := by linarith
  have hc : (1 + h)⁻¹ * h = 1 - (1 + h)⁻¹ := by field_simp [hp.ne'] <;> ring
  have H : (1 + h)⁻¹ • (x + h • b i) = (1 + h)⁻¹ • (x - b i) + b i := by
    rw [smul_add, smul_smul, hc, sub_smul, one_smul, smul_sub]
    abel
  change (1 + h)⁻¹ • (x + h • b i) ∈ convexHull ℝ (range b)
  rw [b.convexHull_eq_nonneg_coord]
  change ∀ k, 0 ≤ b.coord k _
  intro k
  rw [H, edge_coord_step]
  calc
    0 ≤ (1 + h)⁻¹ * (b.coord k x + h * b.coord k (b i)) :=
      mul_nonneg (inv_nonneg.mpr hp.le) (hx k)
    _ = _ := by field_simp [hp.ne'] <;> ring

theorem edgeExpansion_volume (b : AffineBasis (Fin 4) ℝ Space) (i : Fin 4)
    {h : ℝ} (hh : 0 < h) :
    volume (edgeExpansion b i h) = ENNReal.ofReal ((1 + h)^3) * volume (edgeTet b) := by
  have hp : 0 < 1 + h := by linarith
  change volume ((fun x : Space => x + h • b i) ⁻¹'
    ((fun x : Space => (1 + h)⁻¹ • x) ⁻¹' edgeTet b)) = _
  rw [measure_preimage_add_right, Measure.addHaar_preimage_smul volume (inv_ne_zero hp.ne')]
  simp [Space, inv_pow, abs_of_pos (pow_pos hp 3)]

theorem edgeExpansion_slice (b : AffineBasis (Fin 4) ℝ Space) (i j : Fin 4)
    (hij : i ≠ j) (u y : Space) {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hu : d • u = b i - b j) (t₀ : ℝ) (h₀ : t₀ • u + y ∈ edgeTet b) :
    ENNReal.ofReal (h * d) ≤ volume ((fun t : ℝ => t • u + y) ⁻¹'
      (edgeExpansion b i h \ edgeTet b)) := by
  let z := t₀ • u + y
  let a := t₀ - d * b.coord i z
  have hn : ∀ k, 0 ≤ b.coord k z := by
    simpa [edgeTet, b.convexHull_eq_nonneg_coord, z] using h₀
  have H (t : ℝ) (k : Fin 4) : b.coord k (t • u + y) =
      ((t - t₀)/d) * (b.coord k (b i) - b.coord k (b j)) + b.coord k z := by
    have he : t • u + y = ((t - t₀)/d) • (b i - b j) + z := by
      rw [← hu, smul_smul, div_mul_cancel₀ _ hd.ne', sub_smul]
      dsimp [z]
      abel
    rw [he, edge_coord_step]
  have hs : Ico (a - h*d) a ⊆ (fun t : ℝ => t • u + y) ⁻¹'
      (edgeExpansion b i h \ edgeTet b) := by
    rintro t ⟨hl, hr⟩
    have hlow : -(h + b.coord i z) ≤ (t - t₀)/d :=
      (le_div_iff₀ hd).mpr (by dsimp [a] at hl; nlinarith)
    have hstrict : (t - t₀)/d < -b.coord i z :=
      (div_lt_iff₀ hd).mpr (by dsimp [a] at hr; nlinarith)
    have hneg : (t - t₀)/d ≤ 0 := by linarith [hn i]
    constructor
    · apply edgeExpansion_mem b i hh
      intro k
      rw [H]
      by_cases hki : k = i
      · subst k
        simp [AffineBasis.coord_apply, hij] <;> linarith
      · by_cases hkj : k = j
        · subst k
          simp [AffineBasis.coord_apply, hij.symm] <;> linarith [hn j]
        · simpa [AffineBasis.coord_apply, hki, hkj] using hn k
    · intro ht
      have ht' : ∀ k, 0 ≤ b.coord k (t • u + y) := by
        simpa [edgeTet, b.convexHull_eq_nonneg_coord] using ht
      have hk := ht' i
      rw [H] at hk
      simp [AffineBasis.coord_apply, hij] at hk
      linarith
  calc
    _ = volume (Ico (a - h*d) a) := by rw [Real.volume_Ico]; congr 1; ring
    _ ≤ _ := measure_mono hs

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
  simp only [Measure.euclideanHausdorffMeasure, Measure.smul_apply]
  apply congrArg
  exact (he.hausdorffMeasure_image (d := ((2 : ℕ) : ℝ)) (Or.inl (by norm_num)) s).symm

theorem edgeExpansion_estimate (b : AffineBasis (Fin 4) ℝ Space) (i j : Fin 4)
    (hij : i ≠ j) (c : Cylinder) {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hu : d • c.axis = b i - b j) (hB : c.base ⊆ projection c.axis '' edgeTet b) :
    h * d * area c.base + (volume (edgeTet b)).toReal ≤
      (1+h)^3 * (volume (edgeTet b)).toReal := by
  have hK : IsCompact (edgeTet b) := Set.Finite.isCompact_convexHull ℝ (Set.finite_range b)
  have hE : MeasurableSet (edgeExpansion b i h) := by
    apply hK.measurableSet.preimage
    fun_prop
  have hS := hE.diff hK.measurableSet
  have hm := edge_slice_preserving c
  have H : ENNReal.ofReal (h*d) * Measure.euclideanHausdorffMeasure 2 c.base ≤
      volume (edgeExpansion b i h \ edgeTet b) := by
    rw [← edge_base_volume, ← setLIntegral_const,
      ← lintegral_indicator (c.measurable.preimage measurable_subtype_coe),
      ← hm.measure_preimage hS.nullMeasurableSet, Measure.prod_apply (hS.preimage hm.measurable)]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ ((↑) : edgePlane c → Space) ⁻¹' c.base
    · rw [Set.indicator_of_mem hy]
      obtain ⟨z, hz, he⟩ := hB hy
      have he' : (inner ℝ c.axis z) • c.axis + (y : Space) = z := by
        rw [← he]
        unfold projection
        abel
      exact edgeExpansion_slice b i j hij c.axis y hd hh hu (inner ℝ c.axis z) (he' ▸ hz)
    · rw [Set.indicator_of_notMem hy]
      exact zero_le _
  have sub : edgeTet b ⊆ edgeExpansion b i h := by
    intro x hx
    apply edgeExpansion_mem b i hh
    have hn : ∀ k, 0 ≤ b.coord k x := by
      simpa [edgeTet, b.convexHull_eq_nonneg_coord] using hx
    intro k
    have hk : 0 ≤ b.coord k (b i) := by rw [AffineBasis.coord_apply]; split <;> norm_num
    exact add_nonneg (hn k) (mul_nonneg hh.le hk)
  have hf := (hK.measure_lt_top (μ := volume)).ne
  rw [measure_sdiff sub hK.measurableSet.nullMeasurableSet hf] at H
  have hs := (add_le_add H (le_refl (volume (edgeTet b)))).trans_eq
    (tsub_add_cancel_of_le (measure_mono sub))
  rw [edgeExpansion_volume b i hh] at hs
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hs
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top c.finite_area) hf] at hr
  have hp : 0 ≤ (1+h)^3 := by positivity
  simpa only [area, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hh.le hd.le),
    ENNReal.toReal_ofReal hp] using hr

theorem edgeExpansion_limit {A V : ℝ}
    (H : ∀ h : ℝ, 0 < h → h*A + V ≤ (1+h)^3*V) : A ≤ 3*V := by
  have H' (h : ℝ) (hh : 0 < h) : A ≤ (3+3*h+h^2)*V := by
    by_contra! hg
    nlinarith only [H h hh, mul_pos hh (sub_pos.mpr hg)]
  have hc : Continuous (fun h : ℝ => (3+3*h+h^2)*V) := by fun_prop
  have ht : Filter.Tendsto (fun h : ℝ => (3+3*h+h^2)*V)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 (3*V)) := by
    have ht' : ContinuousWithinAt (fun h : ℝ => (3+3*h+h^2)*V) (Ioi 0) 0 :=
      hc.continuousWithinAt
    unfold ContinuousWithinAt at ht'
    simpa using ht'
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))] with h hh
  exact H' h hh

theorem edge_minshadow_bound (b : AffineBasis (Fin 4) ℝ Space) (i j : Fin 4)
    (hij : i ≠ j) (u : Space) {d : ℝ} (hd : 0 < d) (hu₁ : ‖u‖ = 1)
    (hu : d • u = b i - b j) :
    d * minShadowArea (edgeTet b) ≤ 3 * (volume (edgeTet b)).toReal := by
  let K := edgeTet b
  let B := projection u '' K
  have hb : BddBelow {a : ℝ | ∃ w : Space, ‖w‖ = 1 ∧ a = shadowArea K w} := by
    refine ⟨0, ?_⟩
    rintro a ⟨w, _, rfl⟩
    exact ENNReal.toReal_nonneg
  have hmin : minShadowArea K ≤ shadowArea K u := csInf_le hb ⟨u, hu₁, rfl⟩
  apply (mul_le_mul_of_nonneg_left hmin hd.le).trans
  by_cases hinf : Measure.euclideanHausdorffMeasure 2 B = ⊤
  · have hz : shadowArea K u = 0 := by
      change (Measure.euclideanHausdorffMeasure 2 B).toReal = 0
      rw [hinf, ENNReal.toReal_top]
    rw [hz, mul_zero]
    exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  · have hK : IsCompact K := Set.Finite.isCompact_convexHull ℝ (Set.finite_range b)
    have hcont : Continuous (projection u) := by unfold projection; fun_prop
    let c : Cylinder := {
      axis := u
      base := B
      unit_axis := hu₁
      perpendicular := by
        rintro x ⟨z, _, rfl⟩
        simp [projection, inner_sub_right, inner_smul_right, hu₁]
      measurable := (hK.image hcont).measurableSet
      finite_area := hinf }
    apply edgeExpansion_limit
    intro h hh
    simpa only [← mul_assoc] using
      (edgeExpansion_estimate b i j hij c hd hh hu (Subset.rfl))

end



end Problem
