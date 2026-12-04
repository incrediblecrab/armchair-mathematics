```lean
open Filter Topology

-- At a cut, if the second tail is B times the first and BA = AB
-- for the tail shift A, the two-product sum is S z, where z is the
-- zeroth-axis source and S commutes with W. No assumption that B is
-- approximable by tail polynomials is needed.
theorem cut_transfer_orbit_closure
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T S : H →L[ℂ] H) (hc : Commute S T) (z : H)
    (hz : DenseRange (fun p : Polynomial ℂ => (Polynomial.aeval T p) z)) :
    closure (Set.range (fun p : Polynomial ℂ => (Polynomial.aeval T p) (S z))) =
      closure (Set.range S) := by
  have hp (p : Polynomial ℂ) : Commute S (Polynomial.aeval T p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact hp.add_right hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
      exact ((Algebra.commutes a S).symm).mul_right (hc.pow_right n)
  have he (p : Polynomial ℂ) :
      (Polynomial.aeval T p) (S z) = S ((Polynomial.aeval T p) z) :=
    congrArg (fun L : H →L[ℂ] H => L z) (hp p).eq.symm
  apply le_antisymm
  · apply closure_mono
    rintro _ ⟨p, rfl⟩
    exact ⟨_, (he p).symm⟩
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨y, rfl⟩
    have hpre : IsClosed (S ⁻¹' closure
        (Set.range (fun p : Polynomial ℂ => (Polynomial.aeval T p) (S z)))) :=
      isClosed_closure.preimage S.continuous
    apply closure_minimal (s := Set.range (fun p : Polynomial ℂ => (Polynomial.aeval T p) z))
      _ hpre (hz y)
    rintro _ ⟨p, rfl⟩
    exact subset_closure ⟨p, he p⟩

-- For a cut transfer S = U + T C with invertible leading coefficient U,
-- normalize on the right by U⁻¹. The resulting 1 - T L has dense range
-- because the finite geometric sums give actual range approximants.
theorem cut_unit_remainder_dense_range
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    (T L S : H →L[ℂ] H) (hc : Commute T L)
    (hT : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun n : ℕ => ‖T ^ n‖ * r ^ n) atTop (𝓝 0))
    (hfac : ∀ y : H, ∃ z : H, S z = y - (T * L) y) :
    DenseRange S := by
  let R := T * L
  intro y
  have hb (n : ℕ) : ‖(R ^ n) y‖ ≤ (‖T ^ n‖ * ‖L‖ ^ n) * ‖y‖ := by
    calc
      _ ≤ ‖R ^ n‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [show R = T * L from rfl, hc.mul_pow]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))
  have hlim : Tendsto (fun n : ℕ => (R ^ n) y) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    exact squeeze_zero (fun n => norm_nonneg _) hb
      (by simpa using (hT ‖L‖ (norm_nonneg _)).mul_const ‖y‖)
  have hr (n : ℕ) : ∃ z : H, S z = y - (R ^ n) y := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb'⟩ := hfac ((R ^ n) y)
      refine ⟨a + b, ?_⟩
      rw [map_add, ha, hb', pow_succ' R, mul_apply_eq_comp]
      change y - (R ^ n) y + ((R ^ n) y - R ((R ^ n) y)) = _
      abel
  have ht : Tendsto (fun n : ℕ => y - (R ^ n) y) atTop (𝓝 (y - 0)) :=
    tendsto_const_nhds.sub hlim
  exact mem_closure_of_tendsto (by simpa using ht) (Eventually.of_forall hr)
```
