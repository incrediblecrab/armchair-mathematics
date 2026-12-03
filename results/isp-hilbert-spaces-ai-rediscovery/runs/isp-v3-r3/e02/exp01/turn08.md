```lean
theorem normalized_annihilator_of_notMem
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) (u : H) (hu : u ∉ M) :
    ∃ f : H →L[ℂ] ℂ, f u = 1 ∧ M ≤ LinearMap.ker f.toLinearMap := by
  let _ : IsClosed (M : Set H) := hM
  have hq : M.mkQL u ≠ 0 := fun h => hu ((Submodule.Quotient.mk_eq_zero M).mp h)
  have hn : ‖M.mkQL u‖ ≠ 0 := (norm_pos_iff.mpr hq).ne'
  obtain ⟨g, _, hg⟩ := exists_dual_vector ℂ (M.mkQL u) hn
  have hgu : g (M.mkQL u) ≠ 0 := by
    rw [hg]
    change ((‖M.mkQL u‖ : ℝ) : ℂ) ≠ 0
    exact fun h => hn (congrArg Complex.re h)
  refine ⟨(g (M.mkQL u))⁻¹ • (g.comp M.mkQL), ?_, ?_⟩
  · change (g (M.mkQL u))⁻¹ * g (M.mkQL u) = 1
    exact inv_mul_cancel₀ hgu
  · intro v hv
    have hz : M.mkQL v = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hv
    change (g (M.mkQL u))⁻¹ * g (M.mkQL v) = 0
    rw [hz, map_zero, mul_zero]

theorem linear_seed_eq_eigenfunctional_ker
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (u : H) (hu : orbitClosure T u = ⊤) (c : ℂ)
    (f : H →L[ℂ] ℂ) (hfu : f u = 1) (hf : ∀ v : H, f (T v) = c * f v) :
    orbitClosure T (T u - c • u) = LinearMap.ker f.toLinearMap := by
  let M := orbitClosure T (T u - c • u)
  have hx : T u - c • u ∈ M := iterate_mem_orbitClosure T _ 0
  have hi (v : H) (hv : v ∈ M) : T v ∈ M := orbitClosure_invariant T _ hv
  change M = LinearMap.ker f.toLinearMap
  apply le_antisymm
  · apply orbitClosure_le_of_invariant
    · exact f.isClosed_ker
    · intro v hv
      change f v = 0 at hv
      change f (T v) = 0
      rw [hf, hv, mul_zero]
    · change f (T u - c • u) = 0
      simp [hf]
  · let B : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - f.smulRight u
    have hpre : orbitClosure T u ≤ M.comap B.toLinearMap := by
      apply orbitClosure_le_of_invariant
      · exact (orbitClosure_closed T _).preimage B.continuous
      · intro v hv
        change v - f v • u ∈ M at hv
        change T v - f (T v) • u ∈ M
        simpa [hf, smul_sub, smul_smul, mul_comm (f v) c] using
          M.add_mem (hi _ hv) (M.smul_mem (f v) hx)
      · change u - f u • u ∈ M
        simp [hfu]
    rw [hu] at hpre
    intro v hv
    change f v = 0 at hv
    have h : v - f v • u ∈ M := hpre (show v ∈ (⊤ : Submodule ℂ H) from trivial)
    simpa [hv] using h

theorem proper_linear_seed_iff_normalized_eigenfunctional
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (u : H) (hu : orbitClosure T u = ⊤) (c : ℂ) :
    orbitClosure T (T u - c • u) ≠ ⊤ ↔
      ∃ f : H →L[ℂ] ℂ, f u = 1 ∧ ∀ v : H, f (T v) = c * f v := by
  let M := orbitClosure T (T u - c • u)
  let A : H →L[ℂ] H := T - c • ContinuousLinearMap.id ℂ H
  have hcomm (v : H) : A (T v) = T (A v) := by
    change T (T v) - c • T v = T (T v - c • v)
    simp
  constructor
  · intro hp
    have huM : u ∉ M := by
      intro hx
      have h := orbitClosure_le_of_invariant T u M (orbitClosure_closed T _)
        (fun v hv => orbitClosure_invariant T _ hv) hx
      rw [hu] at h
      exact hp (le_antisymm le_top h)
    obtain ⟨f, hfu, hfM⟩ :=
      normalized_annihilator_of_notMem M (orbitClosure_closed T _) u huM
    have hpre : orbitClosure T u ≤ M.comap A.toLinearMap := by
      apply orbitClosure_le_of_invariant
      · exact (orbitClosure_closed T _).preimage A.continuous
      · intro v hv
        change A (T v) ∈ M
        rw [hcomm]
        exact orbitClosure_invariant T _ hv
      · exact iterate_mem_orbitClosure T (T u - c • u) 0
    rw [hu] at hpre
    refine ⟨f, hfu, fun v => ?_⟩
    have hv : A v ∈ M := hpre (show v ∈ (⊤ : Submodule ℂ H) from trivial)
    have hz : f (T v - c • v) = 0 := hfM hv
    simpa [sub_eq_zero] using hz
  · rintro ⟨f, hfu, hf⟩
    rw [linear_seed_eq_eigenfunctional_ker T u hu c f hfu hf]
    intro heq
    have hv : u ∈ LinearMap.ker f.toLinearMap := by rw [heq]; trivial
    exact one_ne_zero (hfu.symm.trans hv)
```
