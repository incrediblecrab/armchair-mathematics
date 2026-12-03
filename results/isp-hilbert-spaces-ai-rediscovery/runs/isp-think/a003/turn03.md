```lean
theorem invariant_of_nonzero_spectral_value_in_compact_commutant
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T K : H →L[ℂ] H) (hKT : Commute K T)
    (hcompact : IsCompact (closure (K '' Metric.closedBall (0 : H) 1)))
    (c : ℂ) (hc : c ≠ 0) (hsp : c ∈ spectrum ℂ K)
    (hns : K ≠ algebraMap ℂ (H →L[ℂ] H) c) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  classical
  by_contra hno
  let A : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) c - K
  have hA (x : H) : A x = c • x - K x := by
    simp [A, Algebra.algebraMap_eq_smul_one]
  have hKT' (x : H) : K (T x) = T (K x) :=
    congrArg (fun (W : H →L[ℂ] H) => W x) hKT.eq
  have hAT (x : H) : A (T x) = T (A x) := by simp [hA, hKT']
  have hAK (x : H) : A (K x) = K (A x) := by simp [hA]
  obtain ⟨p, hp⟩ : ∃ p : H, A p ≠ 0 := by
    by_contra! h
    apply (show A ≠ 0 from sub_ne_zero.mpr (Ne.symm hns))
    ext x
    exact h x
  have hker (x : H) (hx : A x = 0) : x = 0 := by
    by_contra hn
    apply hno
    refine ⟨LinearMap.ker A.toLinearMap, A.isClosed_ker, ?_, ?_, ?_⟩
    · intro he
      have hm : x ∈ LinearMap.ker A.toLinearMap := hx
      rw [he] at hm
      exact hn (by simpa using hm)
    · intro he
      have hm : p ∈ LinearMap.ker A.toLinearMap := by rw [he]; trivial
      exact hp hm
    · intro y hy
      change A y = 0 at hy
      change A (T y) = 0
      rw [hAT, hy, map_zero]

  let F := closure (K '' Metric.closedBall (0 : H) 1)
  have hne : F.Nonempty :=
    ⟨K 0, subset_closure ⟨0, by simp [Metric.mem_closedBall], rfl⟩⟩
  let f (z : H) : ℝ := ‖A z‖ + |‖z‖ - ‖c‖|
  have hcont : Continuous f :=
    A.continuous.norm.add ((continuous_norm.sub continuous_const).abs)
  obtain ⟨v, _, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  have hd : 0 < f v := by
    by_cases hv : v = 0
    · simpa [f, hv] using (norm_pos_iff.mpr hc)
    · exact add_pos_of_pos_of_nonneg
        (norm_pos_iff.mpr (fun h => hv (hker v h))) (abs_nonneg _)
  have hunit (x : H) (hx : ‖x‖ = 1) : f v ≤ (‖K‖ + 1) * ‖A x‖ := by
    have hmem : K x ∈ F :=
      subset_closure ⟨x, by simp [Metric.mem_closedBall, hx], rfl⟩
    have hrev : |‖K x‖ - ‖c‖| ≤ ‖A x‖ := by
      simpa only [hA, norm_smul, hx, mul_one, abs_sub_comm ‖c‖ ‖K x‖] using
        (abs_norm_sub_norm_le (c • x) (K x))
    calc
      f v ≤ f (K x) := by
        first | exact hmin hmem | exact hmin _ hmem | exact hmin.le_of_mem hmem
      _ = ‖K (A x)‖ + |‖K x‖ - ‖c‖| := by
        change ‖A (K x)‖ + |‖K x‖ - ‖c‖| = _
        rw [hAK]
      _ ≤ ‖K‖ * ‖A x‖ + ‖A x‖ := add_le_add (K.le_opNorm _) hrev
      _ = _ := by ring

  let k : NNReal := ⟨(‖K‖ + 1) / f v, div_nonneg (by positivity) hd.le⟩
  have hbound (x : H) : ‖x‖ ≤ (k : ℝ) * ‖A x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hn := norm_pos_iff.mpr hx
    let w : H := ((‖x‖ : ℂ)⁻¹) • x
    have hs : ‖((‖x‖ : ℂ)⁻¹)‖ = ‖x‖⁻¹ := by simp
    have hw : ‖w‖ = 1 := by
      change ‖((‖x‖ : ℂ)⁻¹) • x‖ = 1
      rw [norm_smul, hs, inv_mul_cancel₀ hn.ne']
    have hAw : ‖A w‖ = ‖A x‖ / ‖x‖ := by
      change ‖A (((‖x‖ : ℂ)⁻¹) • x)‖ = _
      rw [map_smul, norm_smul, hs, div_eq_mul_inv, mul_comm]
    have hh := hunit w hw
    rw [hAw, ← mul_div_assoc] at hh
    calc
      ‖x‖ ≤ (‖K‖ + 1) * ‖A x‖ / f v := (le_div_iff₀ hd).mpr
        (by simpa only [mul_comm (f v) ‖x‖] using (le_div_iff₀ hn).mp hh)
      _ = (k : ℝ) * ‖A x‖ := by dsimp [k]; ring
  have ha : AntilipschitzWith k (A : H → H) := by
    have hdist (x y : H) : dist x y ≤ (k : ℝ) * dist (A x) (A y) := by
      simpa only [dist_eq_norm, map_sub] using hbound (x - y)
    first
    | exact AntilipschitzWith.of_le_mul_dist hdist
    | exact antilipschitzWith_iff_le_mul_dist.mpr hdist
  let R := LinearMap.range A.toLinearMap
  have hclosed : IsClosed (R : Set H) := by
    change IsClosed (Set.range (A : H → H))
    first
    | exact (ha.isClosedEmbedding A.continuous).isClosed_range
    | exact (ha.isClosedEmbedding A.uniformContinuous).isClosed_range
    | exact ha.isClosed_range A.continuous
    | exact ha.isClosed_range A.uniformContinuous
    | exact (ha.isUniformEmbedding A.uniformContinuous).isClosedEmbedding.isClosed_range
  have htop : R = ⊤ := by
    by_contra hproper
    apply hno
    refine ⟨R, hclosed, ?_, hproper, ?_⟩
    · intro he
      have hm : A p ∈ R := ⟨p, rfl⟩
      rw [he] at hm
      exact hp (by simpa using hm)
    · rintro y ⟨w, rfl⟩
      exact ⟨T w, hAT w⟩
  let e := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr ha.injective) htop
  apply (show ¬ IsUnit A from hsp)
  refine ⟨⟨A, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · ext x
    exact e.apply_symm_apply x
  · ext x
    exact e.symm_apply_apply x

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H)

#find Filter.Tendsto _ Filter.atTop (nhds (spectralRadius ℂ K))
#find Filter.Tendsto _ Filter.atTop (nhds (spectralRadius ℂ K).toReal)
end
```
