```lean
open Filter Topology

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
      have ha : Commute S (algebraMap ℂ (H →L[ℂ] H) a) := (Algebra.commutes a S).symm
      exact ha.mul_right (hc.pow_right n)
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

theorem cut_dense_product
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S B : H →L[ℂ] H) (hS : DenseRange S) (hB : DenseRange B) :
    DenseRange (S * B) := by
  intro y
  apply closure_minimal (s := Set.range S) _ isClosed_closure (hS y)
  rintro _ ⟨v, rfl⟩
  have hh : IsClosed (S ⁻¹' closure (Set.range (S * B))) :=
    isClosed_closure.preimage S.continuous
  apply closure_minimal (s := Set.range B) _ hh (hB v)
  rintro _ ⟨w, rfl⟩
  exact subset_closure ⟨w, rfl⟩

-- For two head polynomials of unequal vanishing orders, factor out
-- their common power. If the higher-order summand comes from a bounded
-- commuting tail transfer, what remains is z - T(Lz), up to a scalar.
-- L need not be a polynomial limit or preserve the cyclic subspace.
theorem cut_cyclic_delayed_transfer
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    (T L : H →L[ℂ] H) (hc : Commute T L) (hd : DenseRange T)
    (hT : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun n : ℕ => ‖T ^ n‖ * r ^ n) atTop (𝓝 0))
    (z : H) (hz : DenseRange (fun p : Polynomial ℂ => (Polynomial.aeval T p) z))
    (k : ℕ) :
    DenseRange (fun p : Polynomial ℂ =>
      (Polynomial.aeval T p) ((T ^ k) (z - T (L z)))) := by
  let R := T * L
  let S : H →L[ℂ] H := 1 - R
  have hRT : Commute R T := ((Commute.refl T).mul_right hc).symm
  have hST : Commute S T := by
    change (1 - R) * T = T * (1 - R)
    rw [sub_mul, mul_sub, one_mul, mul_one, hRT.eq]
  have hS : DenseRange S := by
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
    have hr (n : ℕ) : y - (R ^ n) y ∈ Set.range S := by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨a, ha⟩ := ih
        refine ⟨a + (R ^ n) y, ?_⟩
        rw [map_add, ha, pow_succ' R, mul_apply_eq_comp]
        change y - (R ^ n) y + ((R ^ n) y - R ((R ^ n) y)) = _
        abel
    have ht : Tendsto (fun n : ℕ => y - (R ^ n) y) atTop (𝓝 (y - 0)) :=
      tendsto_const_nhds.sub hlim
    exact mem_closure_of_tendsto (by simpa using ht) (Eventually.of_forall hr)
  have hpow (n : ℕ) : DenseRange (T ^ n) := by
    induction n with
    | zero =>
      intro y
      exact subset_closure ⟨y, by simp⟩
    | succ n ih =>
      rw [pow_succ]
      exact cut_dense_product _ _ ih hd
  let F := T ^ k * S
  have hFT : Commute F T := ((Commute.refl T).pow_left k).mul_left hST
  have hF : DenseRange F := cut_dense_product _ _ (hpow k) hS
  intro y
  change y ∈ closure (Set.range (fun p : Polynomial ℂ => (Polynomial.aeval T p) (F z)))
  rw [cut_transfer_orbit_closure T F hFT z hz]
  exact hF y
```
