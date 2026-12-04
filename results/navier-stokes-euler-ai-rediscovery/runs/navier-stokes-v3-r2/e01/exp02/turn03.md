```lean
#check HasCompactSupport.iteratedFDeriv
#check ContDiff.continuous_iteratedFDeriv
#check ContDiff.contDiff_fderiv
#check ContDiff.contDiff_fderiv_apply
#check ContDiff.isSymmSndFDerivAt
#check ContDiffAt.isSymmSndFDerivAt
#check IsSymmSndFDerivAt
#check HasCompactSupport.fderiv
#check HasCompactSupport.clm_apply
#check HasCompactSupport.smul_left
#check HasCompactSupport.smul_right
#check IsCompact.bddAbove_image
#check EuclideanSpace.basisFun
#check EuclideanSpace.single
#check LinearMap.trace_smulRight
#check LinearMap.trace_add
#check LinearMap.trace_sub
#check LinearMap.trace_eq_matrix_trace
#check HasFDerivAt.smul_const
#check HasFDerivAt.clm_apply
#check ContinuousLinearMap.apply
#check ContinuousLinearMap.comp_apply
#check fderiv_fun_sub
#check fderiv_sub
#check iteratedFDeriv_zero_eq_comp
#check image_eq_zero_of_notMem_tsupport

private abbrev V := EuclideanSpace ℝ (Fin 3)

private theorem compact_decay (u : V → V) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u x‖ ≤ C / (1 + ‖x‖) ^ K := by
  let g := iteratedFDeriv ℝ m u
  have hg : Continuous g := hu.continuous_iteratedFDeriv (by simp)
  have hcg : HasCompactSupport g := by
    dsimp [g]
    exact?
  have hpow (x : V) : 0 < (1 + ‖x‖) ^ K :=
    Real.rpow_pos_of_pos (by positivity) _
  have hweight : Continuous (fun x : V => (1 + ‖x‖) ^ K) := by
    apply Continuous.rpow_const (by fun_prop)
    exact fun x => Or.inl (ne_of_gt (by positivity))
  obtain ⟨C, hC⟩ := hcg.bddAbove_image (hg.norm.mul hweight).continuousOn
  refine ⟨max 0 C, fun x => (le_div_iff₀ (hpow x)).mpr ?_⟩
  change ‖g x‖ * (1 + ‖x‖) ^ K ≤ max 0 C
  by_cases hx : x ∈ tsupport g
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_right ..)
  · have hz : g x = 0 := by
      by_contra hn
      exact hx (subset_closure hn)
    simpa [hz] using (le_max_left (0:ℝ) C)
```
