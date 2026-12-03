```lean
theorem coplanar_fiber_compact {S : Set (ℝ × ℝ)} (hS : IsCompact S) (t : ℝ) :
    IsCompact (Prod.mk t ⁻¹' S) := by
  apply (hS.image continuous_snd).of_isClosed_subset
  · exact hS.isClosed.preimage (continuous_const.prodMk continuous_id)
  · intro y hy
    exact ⟨(t, y), hy, rfl⟩

theorem coplanar_fiber_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (t : ℝ) :
    Convex ℝ (Prod.mk t ⁻¹' S) := by
  intro x hx y hy c d hc hd hcd
  have he : c • (t, x) + d • (t, y) = (t, c • x + d • y) := by
    apply Prod.ext
    · change c * t + d * t = t
      rw [← add_mul, hcd, one_mul]
    · rfl
  change (t, c • x + d • y) ∈ S
  rw [← he]
  exact hS hx hy hc hd hcd

theorem coplanar_fiber_interval {S : Set (ℝ × ℝ)} (hk : IsCompact S)
    (hc : Convex ℝ S) {t : ℝ} (ht : t ∈ Prod.fst '' S) :
    ∃ l r : ℝ, l ≤ r ∧ Prod.mk t ⁻¹' S = Icc l r := by
  rcases ht with ⟨⟨t, y⟩, hy, rfl⟩
  have hn : (Prod.mk t ⁻¹' S).Nonempty := ⟨y, hy⟩
  obtain ⟨l, hl⟩ := (coplanar_fiber_compact hk t).exists_isLeast hn
  obtain ⟨r, hr⟩ := (coplanar_fiber_compact hk t).exists_isGreatest hn
  refine ⟨l, r, hl.2 hr.1, Subset.antisymm (fun x hx => ⟨hl.2 hx, hr.2 hx⟩) ?_⟩
  exact (coplanar_fiber_convex hc t).ordConnected.out hl.1 hr.1

#check Real.volume_Icc
#check MeasureTheory.integral_indicator_one
#check MeasureTheory.setIntegral_one
#check MeasureTheory.integral_prod
#check MeasureTheory.Integrable.integral_prod_left
#check MeasureTheory.Integrable.integral_prod_right
#check MeasureTheory.Measure.volume_eq_prod
#check MeasureTheory.volume_prod
#check MeasureTheory.Measure.prod_apply
#check MeasureTheory.integrable_indicator_iff
#check MeasureTheory.integrableOn_const
#check IsCompact.measure_lt_top
#check intervalIntegral.integral_of_le
#check MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
#check MeasureTheory.integral_indicator
#check MeasureTheory.Integrable.intervalIntegrable
#check MeasureTheory.Measure.real
#check Set.OrdConnected.out
```
