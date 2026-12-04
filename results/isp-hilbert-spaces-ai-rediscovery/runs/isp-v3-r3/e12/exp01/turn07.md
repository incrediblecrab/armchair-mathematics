```lean
theorem restrict_family_to_dense_core
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (J : X →L[ℂ] Y) (D : ℕ → X →L[ℂ] X) (R : ℕ → Y →L[ℂ] Y)
    (hRJ : ∀ i x, R i (J x) = J (D i x)) :
    ∃ (K : Submodule ℂ Y) (J₀ : X →L[ℂ] K) (R₀ : ℕ → K →L[ℂ] K),
      IsClosed (K : Set Y) ∧ DenseRange J₀ ∧
      (∀ x, (J₀ x : Y) = J x) ∧
      (∀ i z, (R₀ i z : Y) = R i z) ∧
      (∀ i x, R₀ i (J₀ x) = J₀ (D i x)) ∧ ∀ i, ‖R₀ i‖ ≤ ‖R i‖ := by
  let K := (LinearMap.range J.toLinearMap).topologicalClosure
  have hc : IsClosed (K : Set Y) := isClosed_closure
  have hj (x : X) : J x ∈ K :=
    subset_closure (show J x ∈ LinearMap.range J.toLinearMap from ⟨x, rfl⟩)
  let J₀ := J.codRestrict K hj
  have hd : DenseRange J₀ := by
    intro z
    apply closure_subtype.mpr
    have hr : Set.range J ⊆ Subtype.val '' Set.range J₀ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨J₀ x, ⟨x, rfl⟩, rfl⟩
    exact closure_mono hr z.property
  have hi (i : ℕ) : ∀ y ∈ K, R i y ∈ K := by
    have hr : Set.range J ⊆ (R i) ⁻¹' (K : Set Y) := by
      rintro _ ⟨x, rfl⟩
      change R i (J x) ∈ K
      rw [hRJ]
      exact hj _
    exact closure_minimal hr (hc.preimage (R i).continuous)
  let R₀ (i : ℕ) : K →L[ℂ] K := (R i).restrict (hi i)
  exact ⟨K, J₀, R₀, hc, hd, fun _ => rfl, fun _ _ => rfl,
    fun i x => Subtype.ext (hRJ i x), fun i =>
      (R₀ i).opNorm_le_bound (norm_nonneg _) (fun z => (R i).le_opNorm z.val)⟩

theorem simultaneous_kernel_compression
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (B : Y →L[ℂ] X) (R : ℕ → Y →L[ℂ] Y)
    (hker : ∀ i y, B y = 0 → B (R i y) = 0) :
    ∃ (Z : Submodule ℂ Y) (Q : Y →L[ℂ] Z) (B' : Z →L[ℂ] X)
        (R' : ℕ → Z →L[ℂ] Z),
      IsClosed (Z : Set Y) ∧ Function.Surjective Q ∧ Function.Injective B' ∧
      (∀ y, B' (Q y) = B y) ∧ (∀ i y, R' i (Q y) = Q (R i y)) ∧
      ∀ i, ‖R' i‖ ≤ ‖Q‖ * ‖R i‖ := by
  let K := LinearMap.ker B.toLinearMap
  haveI : IsClosed (K : Set Y) := B.isClosed_ker
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  let Q : Y →L[ℂ] ↥Kᗮ := Kᗮ.orthogonalProjectionOnto
  let B' : ↥Kᗮ →L[ℂ] X := B.comp Kᗮ.subtypeL
  let R' (i : ℕ) : ↥Kᗮ →L[ℂ] ↥Kᗮ := (Q.comp (R i)).comp Kᗮ.subtypeL
  have resid (y : Y) : y - (Q y : Y) ∈ K := by
    have hm := Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) y
    change y - (Q y : Y) ∈ Kᗮᗮ at hm
    simpa using hm
  have hsur : Function.Surjective Q := by
    intro z
    refine ⟨z.val, ?_⟩
    change Kᗮ.orthogonalProjectionOnto (z : Y) = z
    first | solve_by_elim | solve | simp | exact?
  have hinj : Function.Injective B' := by
    intro u v huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    change B u.val = B v.val at huv
    have hk : B (u.val - v.val) = 0 := by rw [map_sub, huv, sub_self]
    have hm : u.val - v.val ∈ K ⊓ Kᗮ :=
      ⟨hk, Kᗮ.sub_mem u.property v.property⟩
    rw [K.inf_orthogonal_eq_bot] at hm
    exact hm
  have hBQ (y : Y) : B' (Q y) = B y := by
    have h : B (y - (Q y : Y)) = 0 := resid y
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  refine ⟨Kᗮ, Q, B', R', K.isClosed_orthogonal, hsur, hinj, hBQ, ?_, ?_⟩
  · intro i y
    apply hinj
    change B' (Q (R i (Q y : Y))) = B' (Q (R i y))
    rw [hBQ, hBQ]
    have h := hker i _ (show B (y - (Q y : Y)) = 0 from resid y)
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h.symm
  · intro i
    apply (R' i).opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro z
    calc
      ‖R' i z‖ ≤ ‖Q‖ * ‖R i z.val‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (‖R i‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left ((R i).le_opNorm _) (norm_nonneg _)
      _ = _ := (mul_assoc ..).symm
```
