```lean
theorem consecutive_difference_span_eq_ker
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (b : Fin (m + 1) → E)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤)
    (c : ℂ) (L : E →ₗ[ℂ] ℂ) (heval : ∀ i, L (b i) = c ^ (i : ℕ)) :
    Submodule.span ℂ (Set.range fun i : Fin m => b i.succ - c • b i.castSucc) =
      LinearMap.ker L := by
  let D := Submodule.span ℂ (Set.range fun i : Fin m => b i.succ - c • b i.castSucc)
  change D = LinearMap.ker L
  have hd (i : Fin m) : b i.succ - c • b i.castSucc ∈ D :=
    Submodule.subset_span ⟨i, rfl⟩
  have ht (i : Fin (m + 1)) : b i - c ^ (i : ℕ) • b 0 ∈ D := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      simpa only [smul_sub, smul_smul, sub_add_sub_cancel, Fin.val_castSucc,
        Fin.val_succ, pow_succ'] using D.add_mem (hd i) (D.smul_mem c ih)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change L (b i.succ - c • b i.castSucc) = 0
    simp [heval, pow_succ']
  · let A : E →ₗ[ℂ] E := LinearMap.id - L.smulRight (b 0)
    have hpre : Submodule.span ℂ (Set.range b) ≤ D.comap A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change b i - L (b i) • b 0 ∈ D
      rw [heval]
      exact ht i
    rw [hspan] at hpre
    intro v hv
    have h := hpre (show v ∈ (⊤ : Submodule ℂ E) from trivial)
    change v - L v • b 0 ∈ D at h
    change L v = 0 at hv
    simpa [hv] using h

theorem finite_residuals_eq_eval_fiber
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (b : Fin (m + 1) → E)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤)
    (c : ℂ) (L : E →ₗ[ℂ] ℂ) (heval : ∀ i, L (b i) = c ^ (i : ℕ)) :
    (fun w => b 0 - w) ''
        (Submodule.span ℂ (Set.range fun i : Fin m => b i.succ - c • b i.castSucc) : Set E) =
      {v | L v = 1} := by
  rw [consecutive_difference_span_eq_ker b hspan c L heval]
  have h0 : L (b 0) = 1 := by simpa using heval 0
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    change L w = 0 at hw
    change L (b 0 - w) = 1
    rw [map_sub, h0, hw, sub_zero]
  · intro hv
    change L v = 1 at hv
    refine ⟨b 0 - v, ?_, by abel⟩
    change L (b 0 - v) = 0
    rw [map_sub, h0, hv, sub_self]
```
