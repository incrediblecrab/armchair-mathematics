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
      _ = ∑ a ∈ t, area a.base := by apply Finset.sum_coe_sort
      _ ≤ _ := hsum
      _ ≤ totalArea c + ε := by
        rw [Finset.sum_add_distrib]
        apply add_le_add_left
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have he : δ * ((m : ℝ) + 1) = ε := by
          exact div_mul_cancel₀ _ (by positivity)
        nlinarith

theorem round_violation_of_violation (hD : ∀ c, DiskRefinable c) (h : ¬ P) :
    ∃ K : Set Space, IsConvexBody K ∧ ∃ (m : ℕ) (d : Fin m → Cylinder),
      (∀ j, RoundBase (d j)) ∧ Covers K d ∧ totalArea d < minShadowArea K / 2 := by
  unfold P at h
  push_neg at h
  obtain ⟨K, hK, m, c, hc, hgap⟩ := h
  obtain ⟨n, d, hr, hcov, hcost⟩ :=
    finite_round_reduction hK.1 c hc (fun i => hD (c i))
      (ε := (minShadowArea K / 2 - totalArea c) / 2) (by linarith)
  exact ⟨K, hK, n, d, hr, hcov, by linarith⟩

#check Besicovitch.exists_closedBall_covering_tsum_measure_le
#check Besicovitch.exists_ball_covering_tsum_measure_le
#check Besicovitch.exists_closedBall_covering_tsum_measure_lt
#check Isometry.euclideanHausdorffMeasure_image
#check Isometry.hausdorffMeasure_image
#check Measure.euclideanHausdorffMeasure_eq_volume
#check Finset.sum_coe_sort



end Problem
