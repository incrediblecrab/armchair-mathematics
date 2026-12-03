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
  have ht : IsCompact (edgeTet b) :=
    Set.Finite.isCompact_convexHull ℝ (Set.finite_range b)
  have hT := ht.measure_lt_top (μ := volume)
  have hc : volume (edgeCore b) ≠ ⊤ :=
    ne_top_of_le_ne_top hT.ne (measure_mono (fun _ hx => hx.1))
  let C := fun i : Fin 4 => (fun x : Space => (2 : ℝ) • x - b i) ⁻¹' edgeTet b
  have h : volume (edgeTet b) ≤ volume (edgeCore b) + ∑ i, volume (C i) :=
    (measure_mono (edgeTet_subset_core_union b)).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le volume C)))
  simp only [C, edgeTet_corner_volume, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have hfour : 4 * (ENNReal.ofReal (1 / 8) * volume (edgeTet b)) ≠ ⊤ := by finiteness
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc, hfour⟩) h
  rw [ENNReal.toReal_add hc hfour] at hr
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal] at hr
  linarith

theorem edgeTet_line_mass (b : AffineBasis (Fin 4) ℝ Space) (i j : Fin 4)
    (hij : i ≠ j) (x u : Space) (d : ℝ) (hd : 0 < d) (hu : d • u = b i - b j) :
    volume ((fun t : ℝ => t • u + x) ⁻¹' edgeTet b) +
      volume ((fun t : ℝ => t • u + x) ⁻¹' edgeCore b) ≤ ENNReal.ofReal d := by
  classical
  let F := (fun t : ℝ => t • u + x) ⁻¹' edgeTet b
  let G := (fun t : ℝ => t • u + x) ⁻¹' edgeCore b
  change volume F + volume G ≤ _
  have hsub : G ⊆ F := fun _ ht => ht.1
  by_cases he : F.Nonempty
  swap
  · have hf : F = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    have hg : G = ∅ := Set.eq_empty_of_subset_empty (hf ▸ hsub)
    simp [hf, hg]
  have hstep (t : ℝ) (k : Fin 4) :
      b.coord k (t • u + x) =
        (t / d) * (b.coord k (b i) - b.coord k (b j)) + b.coord k x := by
    have h : (t / d) • (b i - b j) = t • u := by
      rw [← hu, smul_smul, div_mul_cancel₀ _ hd.ne']
    rw [← h, edge_coord_step]
  have hi (t : ℝ) : b.coord i (t • u + x) = t / d + b.coord i x := by
    simp [hstep, AffineBasis.coord_apply, hij]
  have hj (t : ℝ) : b.coord j (t • u + x) = -(t / d) + b.coord j x := by
    simp [hstep, AffineBasis.coord_apply, hij.symm]
  have hn {t : ℝ} (ht : t ∈ F) : ∀ k, 0 ≤ b.coord k (t • u + x) := by
    simpa [F, edgeTet, b.convexHull_eq_nonneg_coord] using ht
  obtain ⟨t₀, ht₀⟩ := he
  let z := t₀ • u + x
  have hsum : b.coord i z + b.coord j z ≤ 1 := calc
    _ = ∑ k ∈ ({i,j} : Finset (Fin 4)), b.coord k z := by simp [hij]
    _ ≤ ∑ k, b.coord k z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hn ht₀ k)
    _ = 1 := b.sum_coord_apply_eq_one z
  change b.coord i (t₀ • u + x) + b.coord j (t₀ • u + x) ≤ 1 at hsum
  rw [hi, hj] at hsum
  have hnon := add_nonneg (hn ht₀ i) (hn ht₀ j)
  rw [hi, hj] at hnon
  have hs₀ : 0 ≤ b.coord i x + b.coord j x := by linarith
  have hs₁ : b.coord i x + b.coord j x ≤ 1 := by linarith
  have hF : F ⊆ Icc (-(b.coord i x) * d) (b.coord j x * d) := by
    intro t ht
    have h₁ := hn ht i
    have h₂ := hn ht j
    rw [hi] at h₁
    rw [hj] at h₂
    exact ⟨(le_div_iff₀ hd).mp (by linarith), (div_le_iff₀ hd).mp (by linarith)⟩
  have hG : G ⊆ Icc ((b.coord j x - 1/2) * d) ((1/2 - b.coord i x) * d) := by
    intro t ht
    have h₁ := ht.2 i
    have h₂ := ht.2 j
    rw [hi] at h₁
    rw [hj] at h₂
    exact ⟨(le_div_iff₀ hd).mp (by linarith), (div_le_iff₀ hd).mp (by linarith)⟩
  refine (add_le_add (measure_mono hF) (measure_mono hG)).trans_eq ?_
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_add]
  · congr 1
    ring
  · nlinarith [mul_nonneg hs₀ hd.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) hd.le]

example (p : Submodule ℝ Space) (s : Set p) :
    Measure.euclideanHausdorffMeasure 2 (((↑) : p → Space) '' s) =
      Measure.euclideanHausdorffMeasure 2 s := by
  have h : Isometry ((↑) : p → Space) := fun _ _ => rfl
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply]
  congr 1
  exact?

#find MeasurePreserving WithLp.ofLp _ _
#check WithLp.volume_preserving_ofLp
#check WithLp.measurePreserving_ofLp
#check MeasureTheory.MeasurePreserving.prod
#check LinearIsometry.measurePreserving
#check InnerProductSpace.volume_preserving_orthonormalBasis_repr



end Problem
