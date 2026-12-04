```lean
theorem read_hilbert_bidual_eval
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : StrongDual ℂ (StrongDual ℂ H)) :
    ∃ v : H, ∀ g : StrongDual ℂ H, w g = g v := by
  let J := InnerProductSpace.toDual ℂ H
  let f : StrongDual ℂ H :=
    { toFun := fun x => star (w (J x))
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp [J, smul_eq_mul]
      cont := by fun_prop }
  refine ⟨J.symm f, ?_⟩
  intro g
  obtain ⟨x, rfl⟩ := J.surjective g
  have he : inner ℂ (J.symm f) x = f x := by
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun q : StrongDual ℂ H => q x) (J.apply_symm_apply f)
  change w (J x) = inner ℂ x (J.symm f)
  calc
    w (J x) = (starRingEnd ℂ) (f x) := by simp [f]
    _ = inner ℂ x (J.symm f) := by rw [← he, inner_conj_symm]

theorem read_hilbert_factor_quotient_scalar
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : X →L[ℂ] X) (A : X →L[ℂ] H) (B : H →L[ℂ] X) (z : ℂ)
    (hBA : ∀ x, R x = B (A x) + z • x)
    (w : StrongDual ℂ (StrongDual ℂ X)) :
    ∃ x : X, ∀ f : StrongDual ℂ X, w (f.comp R) - z * w f = f x := by
  obtain ⟨v, hv⟩ := read_hilbert_bidual_eval (w.comp A.dualMap)
  refine ⟨B v, fun f => ?_⟩
  have heq : f.comp R - z • f = (f.comp B).comp A := by
    ext x
    change f (R x) - z • f x = f (B (A x))
    rw [hBA, map_add, map_smul, add_sub_cancel_right]
  calc
    w (f.comp R) - z * w f = w (f.comp R - z • f) := by simp [smul_eq_mul]
    _ = f (B v) := by rw [heq]; exact hv (f.comp B)
```
