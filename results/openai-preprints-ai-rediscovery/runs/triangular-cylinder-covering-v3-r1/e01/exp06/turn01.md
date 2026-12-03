```lean
theorem mem_carrier_iff_proj (c : Cylinder) (z : Space) :
    z ∈ c.carrier ↔ projection c.axis z ∈ c.base := by
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    simpa [projection, inner_add_right, inner_smul_right, c.perpendicular b hb,
      real_inner_self_eq_norm_sq, c.unit_axis] using hb
  · intro h
    exact ⟨projection c.axis z, h, inner ℝ c.axis z, (sub_add_cancel _ _).symm⟩

theorem projection_axis_neg (u z : Space) : projection (-u) z = projection u z := by
  simp [projection, inner_neg_left]

theorem projection_perp_of_unit (u z : Space) (hu : ‖u‖ = 1) :
    inner ℝ u (projection u z) = 0 := by
  simp [projection, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]

theorem continuous_projection_fixed (u : Space) : Continuous (projection u) := by
  unfold projection
  fun_prop

theorem minShadowArea_le_of_unit (K : Set Space) (u : Space) (hu : ‖u‖ = 1) :
    minShadowArea K ≤ shadowArea K u := by
  apply csInf_le _ ⟨u, hu, rfl⟩
  refine ⟨0, ?_⟩
  rintro a ⟨v, _, rfl⟩
  exact ENNReal.toReal_nonneg

theorem residual_projection_criterion (K : Set Space) {m : ℕ}
    (c : Fin m → Cylinder) (last : Cylinder) :
    (∀ z ∈ K, (∃ i, z ∈ (c i).carrier) ∨ z ∈ last.carrier) ↔
      projection last.axis '' (K \ ⋃ i, (c i).carrier) ⊆ last.base := by
  constructor
  · intro h p hp
    obtain ⟨z, ⟨hz, hnot⟩, rfl⟩ := hp
    rcases h z hz with ⟨i, hi⟩ | hl
    · exact (hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)).elim
    · exact (mem_carrier_iff_proj last z).mp hl
  · intro h z hz
    by_cases hc : ∃ i, z ∈ (c i).carrier
    · exact Or.inl hc
    · apply Or.inr
      apply (mem_carrier_iff_proj last z).mpr
      exact h ⟨z, ⟨hz, fun hi => hc (Set.mem_iUnion.mp hi)⟩, rfl⟩
```
