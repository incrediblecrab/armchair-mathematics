```lean
open scoped NNReal in
/-- Taking `D` to be finitely supported coefficient vectors, the two estimates
on finite column combinations suffice for an injective Hilbert factorization. -/
theorem injective_hilbert_factors_of_column_estimates
    {D X K : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : X →L[ℂ] X) (hA : Function.Injective A)
    (u : D →ₗ[ℂ] X) (v : D →ₗ[ℂ] K) (hu : DenseRange u) (hv : DenseRange v)
    (a b : ℝ) (hupper : ∀ d, ‖v d‖ ≤ a * ‖u d‖)
    (hlower : ∀ d, ‖A (u d)‖ ≤ b * ‖v d‖) :
    ∃ M : Submodule ℂ K, IsClosed (M : Set K) ∧
      ∃ (U : X →L[ℂ] M) (V : M →L[ℂ] X),
        Function.Injective U ∧ Function.Injective V ∧ ∀ x, V (U x) = A x := by
  classical
  have lift {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
      (l : D →ₗ[ℂ] F) (r : D →ₗ[ℂ] G) (hl : DenseRange l)
      (c : ℝ) (hr : ∀ d, ‖r d‖ ≤ c * ‖l d‖) :
      ∃ L : F →L[ℂ] G, ∀ d, L (l d) = r d := by
    let R := (LinearMap.range (l.prod r)).topologicalClosure
    have memR (d : D) : (l d, r d) ∈ R :=
      subset_closure (show (l d, r d) ∈ LinearMap.range (l.prod r) from ⟨d, rfl⟩)
    have hc : IsClosed {z : F × G | ‖z.2‖ ≤ c * ‖z.1‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hsub : (LinearMap.range (l.prod r) : Set (F × G)) ⊆
        {z : F × G | ‖z.2‖ ≤ c * ‖z.1‖} := by
      rintro _ ⟨d, rfl⟩
      exact hr d
    have bound (z : F × G) (hz : z ∈ R) : ‖z.2‖ ≤ c * ‖z.1‖ :=
      closure_minimal hsub hc hz
    haveI : IsClosed (R : Set (F × G)) := isClosed_closure
    letI : CompleteSpace R := IsClosed.completeSpace_coe
    let π : R →L[ℂ] F := (ContinuousLinearMap.fst ℂ F G).comp R.subtypeL
    let k : ℝ≥0 := ⟨max 1 c, zero_le_one.trans (le_max_left _ _)⟩
    have hπ (z : R) : ‖z‖ ≤ (k : ℝ) * ‖π z‖ := by
      change max ‖z.val.1‖ ‖z.val.2‖ ≤ max 1 c * ‖z.val.1‖
      apply max_le
      · calc
          ‖z.val.1‖ = 1 * ‖z.val.1‖ := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · exact (bound _ z.property).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have ha : AntilipschitzWith k π := by
      apply AntilipschitzWith.of_le_mul_dist
      intro x y
      simpa only [dist_eq_norm, map_sub] using hπ (x - y)
    have hclosed : IsClosed (Set.range π) := by
      first
      | exact ha.isClosed_range π.continuous
      | exact ha.isClosed_range π.uniformContinuous
      | exact (ha.isClosedEmbedding π.continuous).isClosed_range
      | exact (ha.isUniformInducing π.uniformContinuous).isClosed_range
    have hinc : Set.range l ⊆ Set.range π := by
      rintro _ ⟨d, rfl⟩
      exact ⟨⟨(l d, r d), memR d⟩, rfl⟩
    have hsur : Function.Surjective π := fun x => closure_minimal hinc hclosed (hl x)
    let e := LinearEquiv.ofBijective π.toLinearMap ⟨ha.injective, hsur⟩
    let L : F →ₗ[ℂ] G := (LinearMap.snd ℂ F G).comp (R.subtype.comp e.symm.toLinearMap)
    have hfst (x : F) : (e.symm x).val.1 = x := e.apply_symm_apply x
    have hL (x : F) : ‖L x‖ ≤ c * ‖x‖ := by
      change ‖(e.symm x).val.2‖ ≤ c * ‖x‖
      simpa only [hfst] using bound _ (e.symm x).property
    refine ⟨L.mkContinuous c hL, fun d => ?_⟩
    let z : R := ⟨(l d, r d), memR d⟩
    have he : e.symm (l d) = z := e.injective (e.apply_symm_apply (l d))
    exact congrArg (fun t : R => t.val.2) he
  obtain ⟨J, hJ⟩ := lift u v hu a hupper
  obtain ⟨B, hB⟩ := lift v (A.toLinearMap.comp u) hv b hlower
  have hBJ (x : X) : B (J x) = A x := by
    have hc : IsClosed {y : X | B (J y) = A y} :=
      isClosed_eq (B.continuous.comp J.continuous) A.continuous
    have hs : Set.range u ⊆ {y : X | B (J y) = A y} := by
      rintro _ ⟨d, rfl⟩
      change B (J (u d)) = A (u d)
      rw [hJ d]
      exact hB d
    exact closure_minimal hs hc (hu x)
  let N := LinearMap.ker B.toLinearMap
  haveI : IsClosed (N : Set K) := B.isClosed_ker
  letI : CompleteSpace N := IsClosed.completeSpace_coe
  let π : K →L[ℂ] N := by
    first | exact N.orthogonalProjectionOnto | exact N.orthogonalProjection
  let Q : K →L[ℂ] K := ContinuousLinearMap.id ℂ K - N.subtypeL.comp π
  have hQ (z : K) : Q z ∈ Nᗮ := by
    change z - (π z : K) ∈ Nᗮ
    dsimp only [π]
    first
    | exact N.sub_starProjection_mem_orthogonal z
    | exact N.sub_orthogonalProjectionOnto_mem_orthogonal z
    | exact N.sub_orthogonalProjection_mem_orthogonal z
    | exact?
  let U : X →L[ℂ] ↥(Nᗮ) := (Q.codRestrict _ hQ).comp J
  let V : ↥(Nᗮ) →L[ℂ] X := B.comp (Nᗮ).subtypeL
  have hVU (x : X) : V (U x) = A x := by
    change B (J x - (π (J x) : K)) = A x
    rw [map_sub, show B (π (J x) : K) = 0 from (π (J x)).property, sub_zero, hBJ]
  refine ⟨Nᗮ, N.isClosed_orthogonal, U, V, ?_, ?_, hVU⟩
  · intro x y h
    exact hA ((hVU x).symm.trans ((congrArg V h).trans (hVU y)))
  · intro x y h
    have hz : x.val - y.val ∈ N := by
      change B (x.val - y.val) = 0
      exact (map_sub B _ _).trans (sub_eq_zero.mpr h)
    have hp : x.val - y.val ∈ Nᗮ := (Nᗮ).sub_mem x.property y.property
    have hself := (N.mem_orthogonal _).mp hp _ hz
    exact Subtype.ext (sub_eq_zero.mp (by simpa using hself))
```
