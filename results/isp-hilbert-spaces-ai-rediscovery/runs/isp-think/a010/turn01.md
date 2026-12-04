```lean
open Filter Topology in
theorem invariant_of_uniformly_nilpotent_orbit_compressions
    {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
    (T : H →L[ℂ] H) (J : E →L[ℂ] H) (Q : H →L[ℂ] E)
    (hJ : Function.Injective J) (hQ : DenseRange Q) (d : ℕ)
    (hnil : ∀ A ∈ Submodule.span ℂ (Set.range fun n : ℕ =>
      (Q.comp (T ^ n)).comp J), A ^ d = 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  classical
  let B (n : ℕ) : E →L[ℂ] E := (Q.comp (T ^ n)).comp J
  let S := Submodule.span ℂ (Set.range B)
  change ∀ A ∈ S, A ^ d = 0 at hnil
  have hB (n : ℕ) : B n ∈ S := Submodule.subset_span ⟨n, rfl⟩
  have hpow (n : ℕ) (z : H) : (T ^ n) z = ((T : H → H)^[n]) z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [pow_succ', Function.iterate_succ_apply'] using congrArg T ih
  induction d with
  | zero =>
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hh := congrArg (fun F : E →L[ℂ] E => F v) (hnil 0 S.zero_mem)
    exact (hv (by simpa only [pow_zero] using hh)).elim
  | succ k ih =>
    by_cases hk : ∀ A ∈ S, A ^ k = 0
    · exact ih hk
    · push_neg at hk
      obtain ⟨A, hA, hD⟩ := hk
      let D := A ^ k
      have hAD : A * D = 0 := (pow_succ' A k).symm.trans (hnil A hA)
      -- For z ≠ 0, cancel z in (A + z • B n)^(k+1) * D = 0, then take z → 0.
      have hsand (n : ℕ) : D * B n * D = 0 := by
        let F (z : ℂ) := (A + z • B n) ^ k * (B n * D)
        have hc : Continuous F := by
          change Continuous (fun z : ℂ => (A + z • B n) ^ k * (B n * D))
          fun_prop
        have hp : F =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 0) := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hz' : z ≠ 0 := hz
          have hn := hnil (A + z • B n) (S.add_mem hA (S.smul_mem z (hB n)))
          have hh := congrArg (fun X : E →L[ℂ] E => X * D) hn
          have hscale : z • F z = 0 := by
            simpa only [F, pow_succ, mul_assoc, add_mul, hAD, zero_add,
              smul_mul_assoc, mul_smul_comm, zero_mul] using hh
          exact (smul_eq_zero.mp hscale).resolve_left hz'
        have ht : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) :=
          hc.continuousAt.continuousWithinAt
        have hz : F 0 = 0 := tendsto_nhds_unique ht (tendsto_const_nhds.congr' hp.symm)
        simpa only [F, zero_smul, add_zero, D, mul_assoc] using hz
      obtain ⟨u, hu⟩ : ∃ u : E, D u ≠ 0 := by
        by_contra! h
        apply hD
        change D = 0
        ext u
        exact h u
      let L := D.comp Q
      have hL : L ≠ 0 := by
        intro h
        have hr : Set.range Q ⊆ (LinearMap.ker D.toLinearMap : Set E) := by
          rintro _ ⟨w, rfl⟩
          exact congrArg (fun F : H →L[ℂ] E => F w) h
        exact hu (closure_minimal hr D.isClosed_ker (hQ u))
      have hv : J (D u) ≠ 0 := fun h => hu (hJ (h.trans J.map_zero.symm))
      apply (exists_invariant_iff_exists_noncyclic T).mpr
      refine ⟨J (D u), hv, ?_⟩
      have hl : orbitClosure T (J (D u)) ≤ LinearMap.ker L.toLinearMap := by
        apply orbitClosure_le_of_iterates_mem _ _ _ L.isClosed_ker
        intro n
        change D (Q (((T : H → H)^[n]) (J (D u)))) = 0
        rw [← hpow n (J (D u))]
        exact congrArg (fun F : E →L[ℂ] E => F u) (hsand n)
      intro he
      rw [he] at hl
      apply hL
      ext w
      exact hl (show w ∈ (⊤ : Submodule ℂ H) from trivial)
```
