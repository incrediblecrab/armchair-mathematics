```lean
def RoundBase (c : Cylinder) : Prop :=
  ∃ x : Space, inner ℝ c.axis x = 0 ∧ ∃ r : ℝ, 0 < r ∧
    c.base = {z : Space | inner ℝ c.axis z = 0} ∩ Metric.ball x r

theorem tube_axis_self (c : Cylinder) : inner ℝ c.axis c.axis = 1 := by
  rw [real_inner_self_eq_norm_sq, c.unit_axis]
  norm_num

theorem tube_projection_perp (c : Cylinder) (z : Space) :
    inner ℝ c.axis (projection c.axis z) = 0 := by
  simp [projection, inner_sub_right, real_inner_smul_right, tube_axis_self]

theorem tube_carrier_iff (c : Cylinder) (z : Space) :
    z ∈ c.carrier ↔ projection c.axis z ∈ c.base := by
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    simpa [projection, inner_add_right, real_inner_smul_right,
      c.perpendicular b hb, tube_axis_self] using hb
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

#check IsCompact.elim_finite_subcover
#check Finset.equivFin
#check Equiv.sum_comp
#check Finset.sum_fiberwise
#check Finset.sum_le_tsum
#check VitaliFamily.exists_disjoint_covering_ae
#check Besicovitch.exists_disjoint_closedBall_covering_ae
#check Measure.euclideanHausdorffMeasure
```
