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


def RoundBase (c : Cylinder) : Prop :=
  ∃ x : Space, inner ℝ c.axis x = 0 ∧ ∃ r : ℝ, 0 < r ∧
    c.base = {z : Space | inner ℝ c.axis z = 0} ∩ Metric.ball x r

theorem tube_projection_perp (c : Cylinder) (z : Space) :
    inner ℝ c.axis (projection c.axis z) = 0 := by
  simp [projection, inner_sub_right, real_inner_smul_right, c.unit_axis]

theorem tube_carrier_iff (c : Cylinder) (z : Space) :
    z ∈ c.carrier ↔ projection c.axis z ∈ c.base := by
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    simpa [projection, inner_add_right, real_inner_smul_right,
      c.perpendicular b hb, c.unit_axis] using hb
  · intro h
    exact ⟨projection c.axis z, h, inner ℝ c.axis z, by simp [projection]⟩

theorem round_carrier_open (c : Cylinder) (hc : RoundBase c) :
    IsOpen c.carrier := by
  obtain ⟨x, _, r, _, hbase⟩ := hc
  have heq : c.carrier = projection c.axis ⁻¹' Metric.ball x r := by
    ext z
    rw [tube_carrier_iff, hbase]
    exact and_iff_right (tube_projection_perp c z)
  rw [heq]
  apply Metric.isOpen_ball.preimage
  unfold projection
  fun_prop

def DiskRefinable (c : Cylinder) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : Set Cylinder,
    (∀ d ∈ D, RoundBase d) ∧
    (∀ z ∈ c.carrier, ∃ d ∈ D, z ∈ d.carrier) ∧
    ∀ t : Finset Cylinder, (∀ d ∈ t, d ∈ D) →
      ∑ d ∈ t, area d.base ≤ area c.base + δ

theorem finite_round_reduction {K : Set Space} (hK : IsCompact K)
    {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c)
    (hD : ∀ i, DiskRefinable (c i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (d : Fin n → Cylinder), (∀ j, RoundBase (d j)) ∧
      Covers K d ∧ totalArea d ≤ totalArea c + ε := by
  classical
  let δ : ℝ := ε / ((m : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose D hround hcov hcost using fun i => hD i δ hδ
  let I := {d : Cylinder // ∃ i, d ∈ D i}
  let U : I → Set Space := fun d => d.val.carrier
  have hopen (d : I) : IsOpen (U d) := by
    obtain ⟨i, hi⟩ := d.property
    exact round_carrier_open _ (hround i _ hi)
  have hcover : K ⊆ ⋃ d, U d := by
    intro z hz
    obtain ⟨i, hi⟩ := hc z hz
    obtain ⟨d, hd, hz'⟩ := hcov i z hi
    exact Set.mem_iUnion.mpr ⟨(⟨d, i, hd⟩ : I), hz'⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  let emb : I ↪ Cylinder := ⟨Subtype.val, Subtype.val_injective⟩
  let t := s.map emb
  have ht (d : Cylinder) (hd : d ∈ t) : ∃ i, d ∈ D i := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hd
    exact a.property
  have hsum : ∑ d ∈ t, area d.base ≤ ∑ i, (area (c i).base + δ) := by
    calc
      _ ≤ ∑ d ∈ t, ∑ i : Fin m, if d ∈ D i then area d.base else 0 := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨i, hi⟩ := ht d hd
        have hnn (j : Fin m) (_ : j ∈ (Finset.univ : Finset (Fin m))) :
            0 ≤ (if d ∈ D j then area d.base else 0) := by
          split_ifs <;> simp [area, ENNReal.toReal_nonneg]
        simpa only [if_pos hi] using (Finset.single_le_sum hnn (Finset.mem_univ i))
      _ = ∑ i : Fin m, ∑ d ∈ t.filter (fun d => d ∈ D i), area d.base := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        hcost i _ fun d hd => (Finset.mem_filter.mp hd).2
  let e := t.equivFin.symm
  refine ⟨t.card, fun j => (e j).val, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := ht _ (e j).property
    exact hround i _ hi
  · intro z hz
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hs hz)
    obtain ⟨ha', hz'⟩ := Set.mem_iUnion.mp ha
    let d : ↥t := ⟨emb a, Finset.mem_map.mpr ⟨a, ha', rfl⟩⟩
    refine ⟨t.equivFin d, ?_⟩
    simpa only [e, Equiv.symm_apply_apply] using (show z ∈ d.val.carrier from hz')
  · change ∑ j, area (e j).val.base ≤ totalArea c + ε
    calc
      _ = ∑ a : ↥t, area a.val.base := e.sum_comp _
      _ = ∑ a ∈ t, area a.base := Finset.sum_coe_sort t (fun a : Cylinder => area a.base)
      _ ≤ _ := hsum
      _ ≤ totalArea c + ε := by
        simp only [totalArea, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have he : δ * ((m : ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
        nlinarith

theorem round_violation_of_violation (hD : ∀ c, DiskRefinable c) (h : ¬ P) :
    ∃ K : Set Space, IsConvexBody K ∧ ∃ (m : ℕ) (d : Fin m → Cylinder),
      (∀ j, RoundBase (d j)) ∧ Covers K d ∧ totalArea d < minShadowArea K / 2 := by
  unfold P at h
  push Not at h
  obtain ⟨K, hK, m, c, hc, hgap⟩ := h
  obtain ⟨n, d, hr, hcov, hcost⟩ :=
    finite_round_reduction hK.1 c hc (fun i => hD (c i))
      (ε := (minShadowArea K / 2 - totalArea c) / 2) (by linarith)
  exact ⟨K, hK, n, d, hr, hcov, by linarith⟩

noncomputable abbrev axisPlane (c : Cylinder) : Submodule ℝ Space := (ℝ ∙ c.axis)ᗮ

theorem axisPlane_mem (c : Cylinder) (z : Space) :
    z ∈ axisPlane c ↔ inner ℝ c.axis z = 0 := by
  unfold axisPlane
  exact?

theorem axisPlane_dim (c : Cylinder) : Module.finrank ℝ (axisPlane c) = 2 := by
  have hn : c.axis ≠ 0 := by
    intro h
    simpa [h] using c.unit_axis
  have hs : Module.finrank ℝ (ℝ ∙ c.axis) = 1 := by exact?
  have ha : Module.finrank ℝ (ℝ ∙ c.axis) + Module.finrank ℝ (axisPlane c) =
      Module.finrank ℝ Space := by unfold axisPlane; exact?
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  omega

theorem axisPlane_measure (c : Cylinder) :
    (Measure.euclideanHausdorffMeasure (X := axisPlane c) 2) = volume := by
  rw [← axisPlane_dim c]
  exact?

theorem base_intrinsic_volume (c : Cylinder) :
    volume ((Subtype.val : axisPlane c → Space) ⁻¹' c.base) =
      Measure.euclideanHausdorffMeasure 2 c.base := by
  have hi : Isometry (Subtype.val : axisPlane c → Space) := fun _ _ => rfl
  have he : Subtype.val '' ((Subtype.val : axisPlane c → Space) ⁻¹' c.base) = c.base := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z, (axisPlane_mem c z).2 (c.perpendicular z hz)⟩, hz, rfl⟩
  rw [← axisPlane_measure c, ← he, hi.euclideanHausdorffMeasure_image]
  rw [Set.preimage_image_eq _ Subtype.val_injective]

theorem disk_intrinsic_volume (c : Cylinder) (x : axisPlane c) (r : ℝ) :
    Measure.euclideanHausdorffMeasure 2
      ({z : Space | inner ℝ c.axis z = 0} ∩ Metric.ball (x : Space) r) =
    volume (Metric.ball x r) := by
  have hi : Isometry (Subtype.val : axisPlane c → Space) := fun _ _ => rfl
  have he : Subtype.val '' (Metric.ball x r) =
      {z : Space | inner ℝ c.axis z = 0} ∩ Metric.ball (x : Space) r := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(axisPlane_mem c _).1 y.property, hy⟩
    · rintro ⟨h, hz⟩
      exact ⟨⟨z, (axisPlane_mem c _).2 h⟩, hz, rfl⟩
  rw [← he, hi.euclideanHausdorffMeasure_image, axisPlane_measure]

theorem closed_disks_pointwise (c : Cylinder) {η : ENNReal} (hη : η ≠ 0) :
    ∃ (t : Set (axisPlane c)) (r : axisPlane c → ℝ), t.Countable ∧
      (∀ x ∈ t, 0 < r x) ∧
      (Subtype.val : axisPlane c → Space) ⁻¹' c.base ⊆ ⋃ x ∈ t, Metric.closedBall x (r x) ∧
      ∑' x : t, volume (Metric.closedBall x.val (r x.val)) ≤
        Measure.euclideanHausdorffMeasure 2 c.base + η := by
  obtain ⟨t, r, ht, _, hr, hcov, hcost⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le (volume : Measure (axisPlane c))
      hη (fun _ => Set.Ioi 0) (Subtype.val ⁻¹' c.base) (by
        intro x hx δ hδ
        exact ⟨δ/2, by change 0 < δ/2; linarith, by constructor <;> linarith⟩)
  exact ⟨t, r, ht, hr, hcov, by rwa [base_intrinsic_volume] at hcost⟩

#check Measure.addHaar_ball
#check Measure.addHaar_closedBall
#check Measure.addHaar_real_ball
#check measure_ball_pos
#check ENNReal.tsum_mul_left
#check ENNReal.sum_le_tsum
#check ENNReal.toReal_sum
#check ENNReal.toReal_le_toReal
#check ENNReal.ofReal_mul
#check ENNReal.ofReal_add
#check Finset.sum_image
#check Finset.sum_le_sum_of_subset_of_nonneg



end Problem
