```lean
open scoped NNReal in
theorem injective_hilbert_factors_of_column_bounds
    {X K : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : X →L[ℂ] X) (hA : Function.Injective A)
    (u : ℕ → X) (v : ℕ → K)
    (hu : Dense (Submodule.span ℂ (Set.range u) : Set X))
    (c b : ℝ≥0)
    (hb : ∀ z ∈ Submodule.span ℂ (Set.range fun n : ℕ => (u n, v n)),
      ‖z.2‖ ≤ (c : ℝ) * ‖z.1‖ ∧ ‖A z.1‖ ≤ (b : ℝ) * ‖z.2‖) :
    ∃ (D : Submodule ℂ K) (L : Submodule ℂ D),
      IsClosed (D : Set K) ∧ IsClosed (L : Set D) ∧
      ∃ (U : X →L[ℂ] L) (V : L →L[ℂ] X),
        Function.Injective U ∧ Function.Injective V ∧ ∀ x, V (U x) = A x := by
  classical
  have graph {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (R : Submodule ℂ (E × F)) (k : ℝ≥0)
      (hR : ∀ z ∈ R, ‖z.2‖ ≤ (k : ℝ) * ‖z.1‖) :
      ∃ D : Submodule ℂ E, IsClosed (D : Set E) ∧
        ∃ f : D →L[ℂ] F, ∀ z ∈ R, ∃ hz : z.1 ∈ D, f ⟨z.1, hz⟩ = z.2 := by
    let G := R.topologicalClosure
    letI : IsClosed (G : Set (E × F)) := isClosed_closure
    letI : CompleteSpace G := IsClosed.completeSpace_coe
    let p : G →L[ℂ] E := (ContinuousLinearMap.fst ℂ E F).comp G.subtypeL
    let q : G →L[ℂ] F := (ContinuousLinearMap.snd ℂ E F).comp G.subtypeL
    have hclosed : IsClosed {z : E × F | ‖z.2‖ ≤ (k : ℝ) * ‖z.1‖} :=
      isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)
    have hq (w : G) : ‖q w‖ ≤ (k : ℝ) * ‖p w‖ :=
      closure_minimal hR hclosed w.property
    have hp (w : G) : ‖w‖ ≤ ((max 1 k : ℝ≥0) : ℝ) * ‖p w‖ := by
      change max ‖p w‖ ‖q w‖ ≤ _
      apply max_le
      · calc
          ‖p w‖ = (1 : ℝ) * ‖p w‖ := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast le_max_left (1 : ℝ≥0) k) (norm_nonneg _)
      · exact (hq w).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast le_max_right (1 : ℝ≥0) k) (norm_nonneg _))
    have ha : AntilipschitzWith (max 1 k) p := by
      first
      | apply AntilipschitzWith.of_le_mul_dist
      | apply antilipschitzWith_iff_le_mul_dist.mpr
      intro w z
      simpa only [dist_eq_norm, map_sub] using hp (w - z)
    let D := LinearMap.range p.toLinearMap
    have hD : IsClosed (D : Set E) := by
      change IsClosed (Set.range p)
      first
      | exact ha.isClosed_range p.uniformContinuous
      | exact ha.isClosed_range p.continuous
      | exact (ha.isClosedEmbedding p.uniformContinuous).isClosed_range
      | exact (ha.isClosedEmbedding p.continuous).isClosed_range
      | exact (ha.isComplete_range p.uniformContinuous).isClosed
    let e : G ≃ₗ[ℂ] D := LinearEquiv.ofInjective p.toLinearMap ha.injective
    have he (z : D) : p (e.symm z) = (z : E) :=
      congrArg Subtype.val (e.apply_symm_apply z)
    let f₀ := q.toLinearMap.comp e.symm.toLinearMap
    let f : D →L[ℂ] F := f₀.mkContinuous (k : ℝ) (fun z => by
      change ‖q (e.symm z)‖ ≤ (k : ℝ) * ‖(z : E)‖
      simpa only [he] using hq (e.symm z))
    refine ⟨D, hD, f, ?_⟩
    intro z hz
    let w : G := ⟨z, subset_closure hz⟩
    refine ⟨⟨w, rfl⟩, ?_⟩
    exact congrArg q (e.symm_apply_apply w)
  let R := Submodule.span ℂ (Set.range fun n : ℕ => (u n, v n))
  have hpair (n : ℕ) : (u n, v n) ∈ R := Submodule.subset_span ⟨n, rfl⟩
  obtain ⟨D₀, hc₀, f, hf⟩ := graph R c (fun z hz => (hb z hz).1)
  have hspan : Submodule.span ℂ (Set.range u) ≤ D₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact (hf _ (hpair n)).choose
  have hfull (x : X) : x ∈ D₀ :=
    closure_minimal (show (Submodule.span ℂ (Set.range u) : Set X) ⊆ D₀ from hspan)
      hc₀ (hu x)
  let j₀ : X →L[ℂ] K := f.comp ((ContinuousLinearMap.id ℂ X).codRestrict D₀ hfull)
  have hcol (z : X × K) (hz : z ∈ R) : j₀ z.1 = z.2 := (hf z hz).choose_spec
  have hpr : Submodule.span ℂ (Set.range u) ≤ R.map (LinearMap.fst ℂ X K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact ⟨(u n, v n), hpair n, rfl⟩
  have hdom (x : X) : ‖A x‖ ≤ (b : ℝ) * ‖j₀ x‖ := by
    have hc : IsClosed {w : X | ‖A w‖ ≤ (b : ℝ) * ‖j₀ w‖} :=
      isClosed_le A.continuous.norm (continuous_const.mul j₀.continuous.norm)
    refine closure_minimal ?_ hc (hu x)
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hpr hw
    change ‖A z.1‖ ≤ (b : ℝ) * ‖j₀ z.1‖
    rw [hcol z hz]
    exact (hb z hz).2
  obtain ⟨D, hcD, g, hg⟩ := graph (LinearMap.range (j₀.prod A).toLinearMap) b (by
    rintro _ ⟨x, rfl⟩
    exact hdom x)
  have hxD (x : X) : ∃ h : j₀ x ∈ D, g ⟨j₀ x, h⟩ = A x :=
    hg (j₀ x, A x) ⟨x, rfl⟩
  let j := j₀.codRestrict D (fun x => (hxD x).choose)
  have hgj (x : X) : g (j x) = A x := (hxD x).choose_spec
  letI : IsClosed (D : Set K) := hcD
  letI : CompleteSpace D := IsClosed.completeSpace_coe
  let N := LinearMap.ker g.toLinearMap
  letI : IsClosed (N : Set D) := g.isClosed_ker
  letI : CompleteSpace N := IsClosed.completeSpace_coe
  let pr : D →L[ℂ] N := by
    first | exact N.orthogonalProjectionOnto | exact N.orthogonalProjection
  let Q : D →L[ℂ] D := ContinuousLinearMap.id ℂ D - N.subtypeL.comp pr
  have hQ (w : D) : Q w ∈ Nᗮ := by
    change w - (pr w : D) ∈ Nᗮ
    dsimp only [pr]
    first
    | exact N.sub_starProjection_mem_orthogonal w
    | exact N.sub_orthogonalProjectionOnto_mem_orthogonal w
    | exact N.sub_orthogonalProjection_mem_orthogonal w
    | exact?
  let U := (Q.codRestrict Nᗮ hQ).comp j
  let V := g.comp Nᗮ.subtypeL
  have hVU (x : X) : V (U x) = A x := by
    change g (j x - (pr (j x) : D)) = A x
    have hz : g (pr (j x) : D) = 0 := (pr (j x)).property
    rw [map_sub, hz, sub_zero, hgj]
  refine ⟨D, Nᗮ, hcD, N.isClosed_orthogonal, U, V, ?_, ?_, hVU⟩
  · intro x y h
    exact hA ((hVU x).symm.trans ((congrArg V h).trans (hVU y)))
  · intro w z h
    have hn : ((w - z : Nᗮ) : D) ∈ N := by
      change V (w - z) = 0
      rw [map_sub, h, sub_self]
    have hi := (N.mem_orthogonal _).mp (w - z).property _ hn
    have hz : ((w - z : Nᗮ) : D) = 0 := by
      apply Subtype.ext
      simpa using hi
    exact sub_eq_zero.mp (Subtype.ext hz)
```
