```lean
section

set_option maxHeartbeats 1600000

private theorem am_swap_variables (R : Type) [CommRing R] [Algebra ℂ R] :
    ∃ W : Polynomial (Polynomial R) ≃ₐ[ℂ] Polynomial (Polynomial R),
      (∀ r : R, W (Polynomial.C (Polynomial.C r)) = Polynomial.C (Polynomial.C r)) ∧
      W (Polynomial.C (Polynomial.X : Polynomial R)) = Polynomial.X ∧
      W Polynomial.X = Polynomial.C (Polynomial.X : Polynomial R) := by
  let c : R →ₐ[ℂ] Polynomial R := Polynomial.CAlgHom
  let d : Polynomial R →ₐ[ℂ] Polynomial (Polynomial R) := Polynomial.CAlgHom
  let F : Polynomial R →ₐ[ℂ] Polynomial (Polynomial R) :=
    Polynomial.eval₂AlgHom (d.comp c) Polynomial.X (fun _ => Commute.all _ _)
  let w : Polynomial (Polynomial R) →ₐ[ℂ] Polynomial (Polynomial R) :=
    Polynomial.eval₂AlgHom F (Polynomial.C (Polynomial.X : Polynomial R))
      (fun _ => Commute.all _ _)
  have wc (p : Polynomial R) : w (Polynomial.C p) = F p := by
    simp [w, Polynomial.eval₂AlgHom_apply]
  have wcc (r : R) :
      w (Polynomial.C (Polynomial.C r)) = Polynomial.C (Polynomial.C r) := by
    rw [wc]
    change F (Polynomial.C r) = (d.comp c) r
    simp [F, Polynomial.eval₂AlgHom_apply]
  have wcx : w (Polynomial.C (Polynomial.X : Polynomial R)) = Polynomial.X := by
    rw [wc]
    simp [F, Polynomial.eval₂AlgHom_apply]
  have wx : w Polynomial.X = Polynomial.C (Polynomial.X : Polynomial R) := by
    simp [w, Polynomial.eval₂AlgHom_apply]
  have hi : w.comp w = AlgHom.id ℂ _ := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro r
        change w (w (Polynomial.C (Polynomial.C r))) = Polynomial.C (Polynomial.C r)
        rw [wcc, wcc]
      · change w (w (Polynomial.C (Polynomial.X : Polynomial R))) =
          Polynomial.C (Polynomial.X : Polynomial R)
        rw [wcx, wx]
    · change w (w Polynomial.X) = Polynomial.X
      rw [wx, wcx]
  exact ⟨AlgEquiv.ofAlgHom w w hi hi, wcc, wcx, wx⟩

private theorem am_extend_coefficients {B : Type} [CommRing B] [Algebra ℂ B]
    (T : B ≃ₐ[ℂ] B) :
    ∃ M : Polynomial B ≃ₐ[ℂ] Polynomial B,
      (∀ b : B, M (Polynomial.C b) = Polynomial.C (T b)) ∧
      M Polynomial.X = Polynomial.X := by
  let lift (u : B →ₐ[ℂ] B) : Polynomial B →ₐ[ℂ] Polynomial B :=
    Polynomial.eval₂AlgHom ((Polynomial.CAlgHom : B →ₐ[ℂ] Polynomial B).comp u)
      Polynomial.X (fun _ => Commute.all _ _)
  have lc (u : B →ₐ[ℂ] B) (b : B) :
      lift u (Polynomial.C b) = Polynomial.C (u b) := by
    simp [lift, Polynomial.eval₂AlgHom_apply]
  have lx (u : B →ₐ[ℂ] B) : lift u Polynomial.X = Polynomial.X := by
    simp [lift, Polynomial.eval₂AlgHom_apply]
  have hi (v : B ≃ₐ[ℂ] B) :
      (lift v.toAlgHom).comp (lift v.symm.toAlgHom) = AlgHom.id ℂ _ := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro b
      change lift v.toAlgHom (lift v.symm.toAlgHom (Polynomial.C b)) = Polynomial.C b
      simpa only [lc] using congrArg (fun z : B => Polynomial.C z) (v.apply_symm_apply b)
    · change lift v.toAlgHom (lift v.symm.toAlgHom Polynomial.X) = Polynomial.X
      rw [lx, lx]
  exact ⟨AlgEquiv.ofAlgHom (lift T.toAlgHom) (lift T.symm.toAlgHom)
    (hi T) (hi T.symm), lc T.toAlgHom, lx T.toAlgHom⟩

theorem affine_modification_stable_rectification
    {R : Type} [CommRing R] [Algebra ℂ R]
    (a f a' f' : R) (h : Polynomial R)
    (T : Polynomial R ≃ₐ[ℂ] Polynomial R)
    (ha : T (Polynomial.C a) = Polynomial.C a')
    (hf : T (Polynomial.C f) = Polynomial.C f' + Polynomial.X + Polynomial.C a' * h) :
    ∃ E : Polynomial (Polynomial R) ≃ₐ[ℂ] Polynomial (Polynomial R),
      E (Polynomial.C (Polynomial.C f - Polynomial.C a * (Polynomial.X : Polynomial R))) =
        Polynomial.X := by
  obtain ⟨W, wcc, wcx, wx⟩ := am_swap_variables R
  obtain ⟨M, mc, mx⟩ := am_extend_coefficients T
  let shift (p : Polynomial R) := (Polynomial.algEquivAevalXAddC p).restrictScalars ℂ
  have sc (p q : Polynomial R) : shift p (Polynomial.C q) = Polynomial.C q :=
    (Polynomial.algEquivAevalXAddC p).commutes q
  have sx (p : Polynomial R) : shift p Polynomial.X = Polynomial.X + Polynomial.C p := by
    change Polynomial.algEquivAevalXAddC p Polynomial.X = Polynomial.X + Polynomial.C p
    rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X]
  have front :
      W (Polynomial.C (Polynomial.C f - Polynomial.C a * (Polynomial.X : Polynomial R))) =
        Polynomial.C (Polynomial.C f) - Polynomial.C (Polynomial.C a) * Polynomial.X := by
    simp only [map_sub, map_mul, wcc, wcx]
  have move :
      shift h (M (Polynomial.C (Polynomial.C f) - Polynomial.C (Polynomial.C a) * Polynomial.X)) =
        (Polynomial.C (Polynomial.C f') - Polynomial.C (Polynomial.C a') * Polynomial.X) +
          Polynomial.C (Polynomial.X : Polynomial R) := by
    simp only [map_sub, map_mul, mc, mx, hf, ha, map_add, sc, sx]
    ring
  have back :
      W ((Polynomial.C (Polynomial.C f') - Polynomial.C (Polynomial.C a') * Polynomial.X) +
          Polynomial.C (Polynomial.X : Polynomial R)) =
        Polynomial.C (Polynomial.C f' - Polynomial.C a' * (Polynomial.X : Polynomial R)) +
          Polynomial.X := by
    simp only [map_add, map_sub, map_mul, wcc, wcx, wx]
  let s : Polynomial R := Polynomial.C f' - Polynomial.C a' * Polynomial.X
  refine ⟨(((W.trans M).trans (shift h)).trans W).trans (shift (-s)), ?_⟩
  change shift (-s) (W (shift h (M (W (Polynomial.C
    (Polynomial.C f - Polynomial.C a * (Polynomial.X : Polynomial R))))))) = Polynomial.X
  rw [front, move, back]
  change shift (-s) (Polynomial.C s + Polynomial.X) = Polynomial.X
  rw [map_add, sc, sx, map_neg]
  ring

end
```
