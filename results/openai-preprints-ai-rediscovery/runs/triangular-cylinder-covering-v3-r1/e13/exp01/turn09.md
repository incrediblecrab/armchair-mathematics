```lean
theorem mesh_price_le_of_carrier {S : Set Space} (c : Cylinder)
    (hs : S ⊆ c.carrier) : minShadowArea S ≤ area c.base := by
  have himg : projection c.axis '' S ⊆ c.base := by
    rintro _ ⟨x, hx, rfl⟩
    have H := hs hx
    rwa [quarterGrid_carrier_eq_preimage] at H
  calc
    minShadowArea S ≤ shadowArea S c.axis := by
      apply csInf_le _ ⟨c.axis, c.unit_axis, rfl⟩
      refine ⟨0, ?_⟩
      rintro s ⟨u, hu, rfl⟩
      exact ENNReal.toReal_nonneg
    _ ≤ area c.base :=
      ENNReal.toReal_mono c.finite_area (measure_mono himg)

-- A strict open convex-cylinder cover cannot escape detection on arbitrarily
-- fine meshes: the entire convex hull of every assigned cluster can be priced
-- against its one original cylinder. Cells need only meet K, not lie in K.
theorem mesh_open_cover_refinement {K : Set Space} (hK : IsCompact K)
    {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c)
    (ho : ∀ i, IsOpen (c i).carrier) (hv : ∀ i, Convex ℝ (c i).carrier) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (S : Fin n → Set Space),
      (∀ j, (K ∩ S j).Nonempty) →
      (∀ j, ∀ x ∈ S j, ∀ y ∈ S j, dist x y < ε) →
      ∃ label : Fin n → Fin m,
        let G := fun i : Fin m =>
          convexHull ℝ (⋃ j : {j : Fin n // label j = i}, S j.val)
        (∀ i, G i ⊆ (c i).carrier) ∧
          (∑ i, minShadowArea (G i)) ≤ totalArea c := by
  classical
  have hcov : K ⊆ ⋃ i, (c i).carrier :=
    fun x hx => Set.mem_iUnion.mpr (hc x hx)
  obtain ⟨ε, hε, hball⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∃ i, Metric.ball x ε ⊆ (c i).carrier := by
    first
    | exact lebesgue_number_lemma_of_metric hK ho hcov
    | exact Metric.lebesgue_number_lemma_of_metric hK ho hcov
    | exact?
  refine ⟨ε, hε, ?_⟩
  intro n S hmeet hsmall
  have hassign (j : Fin n) : ∃ i, S j ⊆ (c i).carrier := by
    obtain ⟨x, hxK, hxS⟩ := hmeet j
    obtain ⟨i, hi⟩ := hball x hxK
    exact ⟨i, fun y hy => hi (Metric.mem_ball.mpr (hsmall j y hy x hxS))⟩
  choose label hl using hassign
  refine ⟨label, ?_⟩
  dsimp only
  have hG (i : Fin m) :
      convexHull ℝ (⋃ j : {j : Fin n // label j = i}, S j.val) ⊆ (c i).carrier := by
    apply convexHull_min _ (hv i)
    apply Set.iUnion_subset
    intro j
    exact j.property ▸ hl j.val
  exact ⟨hG, Finset.sum_le_sum fun i _ => mesh_price_le_of_carrier (c i) (hG i)⟩
```
