```lean
theorem adjoint_polynomial_gap_gives_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (a y : H) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c)
    (hg : ∀ p : Polynomial ℂ, c ≤ ‖a - (Polynomial.aeval (ContinuousLinearMap.adjoint T) p) y‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let A := ContinuousLinearMap.adjoint T
  let v (p : Polynomial ℂ) : H := (Polynomial.aeval A p) y
  let S : Submodule ℂ H :=
    { carrier := Set.range v
      zero_mem' := ⟨0, by simp [v]⟩
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, by simp [v]⟩
      smul_mem' := by
        rintro z _ ⟨p, rfl⟩
        exact ⟨z • p, by simp [v]⟩ }
  have hS : (S : Set H) ⊆ {w : H | c ≤ ‖a - w‖} := by
    rintro _ ⟨p, rfl⟩
    exact hg p
  have hcl := closure_minimal hS
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
  have hyS : y ∈ S := ⟨1, by simp [v]⟩
  refine ⟨Sᗮ, S.isClosed_orthogonal, ?_, ?_, ?_⟩
  · intro hb
    have ht : S.topologicalClosure = ⊤ := by
      rw [← S.orthogonal_orthogonal_eq_closure, hb]
      simp
    have ha : a ∈ S.topologicalClosure := by simp [ht]
    have hca : c ≤ ‖a - a‖ := hcl ha
    exact hc.not_ge (by simpa using hca)
  · intro ht
    have hyo : y ∈ Sᗮ := by simp [ht]
    exact hy (by simpa using (S.mem_orthogonal y).mp hyo y hyS)
  · intro x hx
    apply (S.mem_orthogonal _).mpr
    rintro _ ⟨p, rfl⟩
    have hA : A (v p) ∈ S := ⟨Polynomial.X * p, by simp [v]⟩
    exact (ContinuousLinearMap.adjoint_inner_left T x (v p)) ▸
      (S.mem_orthogonal x).mp hx (A (v p)) hA

noncomputable def weakRieszVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : WeakDual ℂ H) : H :=
  (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual f)

theorem weakRieszVec_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : WeakDual ℂ H) (v : H) :
    inner ℂ (weakRieszVec f) v = f v := by
  rw [← InnerProductSpace.toDual_apply_apply]
  simp [weakRieszVec]

theorem continuous_weakRieszVec_coord {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) (u : H) :
    Continuous fun f : WeakDual ℂ H => inner ℂ u (B (weakRieszVec f)) := by
  have h (f : WeakDual ℂ H) :
      inner ℂ u (B (weakRieszVec f)) = star (f (ContinuousLinearMap.adjoint B u)) := by
    calc
      _ = inner ℂ (ContinuousLinearMap.adjoint B u) (weakRieszVec f) :=
        (ContinuousLinearMap.adjoint_inner_left B _ _).symm
      _ = (starRingEnd ℂ) (inner ℂ (weakRieszVec f) (ContinuousLinearMap.adjoint B u)) :=
        (inner_conj_symm _ _).symm
      _ = _ := by rw [weakRieszVec_inner]; rfl
  simp_rw [h]
  exact (WeakDual.eval_continuous (ContinuousLinearMap.adjoint B u)).star

#check Orthonormal.sum_inner_products_le
#check Orthonormal.norm_sum
#check Orthonormal.inner_right_finsupp
#check Submodule.starProjection
#check Submodule.starProjection_apply
#check OrthogonalProjection
#check Continuous.finset_sum
#check IsCompact.elim_finite_subcover
```
