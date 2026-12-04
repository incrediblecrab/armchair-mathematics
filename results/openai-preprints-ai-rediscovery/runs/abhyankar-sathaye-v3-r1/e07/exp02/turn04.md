```lean
open scoped Polynomial

theorem exchange_lift_fixing_divisor {k R : Type*} [CommRing k] [CommRing R]
    [IsDomain R] [Algebra k R] (a : R) (ha : a ≠ 0) (q : R[X])
    (σ : R[X] ≃ₐ[k] R[X]) (haσ : σ (Polynomial.C a) = Polynomial.C a)
    (hXσ : σ Polynomial.X = Polynomial.X - Polynomial.C a * q) :
    ∃ τ : R[X] ≃ₐ[k] R[X], τ Polynomial.X =
      Polynomial.X - Polynomial.aeval (Polynomial.C a * Polynomial.X : R[X]) q := by
  let ρ : R[X] →ₐ[k] R[X] :=
    (Polynomial.aeval (Polynomial.C a * Polynomial.X : R[X]) :
      R[X] →ₐ[R] R[X]).restrictScalars k
  have rC (r : R) : ρ (Polynomial.C r) = Polynomial.C r :=
    (Polynomial.aeval (Polynomial.C a * Polynomial.X : R[X])).commutes r
  have rX : ρ Polynomial.X = Polynomial.C a * Polynomial.X := Polynomial.aeval_X _
  have ext' (f g : R[X] →ₐ[k] R[X])
      (hc : ∀ r : R, f (Polynomial.C r) = g (Polynomial.C r))
      (hx : f Polynomial.X = g Polynomial.X) : f = g := by
    apply AlgHom.ext
    intro p
    induction p using Polynomial.induction_on' with
    | add p t hp ht => simp only [map_add, hp, ht]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, hc, hx]
  let L (f : R[X] →ₐ[k] R[X]) (v : R[X]) :=
    Polynomial.eval₂AlgHom ((ρ.comp f).comp Polynomial.CAlgHom) v
      (fun _ => Commute.all _ _)
  have lC (f : R[X] →ₐ[k] R[X]) (v : R[X]) (r : R) :
      L f v (Polynomial.C r) = ρ (f (Polynomial.C r)) := by
    simp [L, Polynomial.eval₂AlgHom_apply]
  have lX (f : R[X] →ₐ[k] R[X]) (v : R[X]) : L f v Polynomial.X = v := by
    simp [L, Polynomial.eval₂AlgHom_apply]
  have natural (f : R[X] →ₐ[k] R[X]) (v : R[X])
      (hf : f (Polynomial.C a) = Polynomial.C a)
      (hv : Polynomial.C a * v = ρ (f Polynomial.X)) (p : R[X]) :
      L f v (ρ p) = ρ (f p) := by
    have e : (L f v).comp ρ = ρ.comp f := by
      apply ext'
      · intro r
        change L f v (ρ (Polynomial.C r)) = ρ (f (Polynomial.C r))
        rw [rC, lC]
      · change L f v (ρ Polynomial.X) = ρ (f Polynomial.X)
        rw [rX, map_mul, lC, hf, rC, lX, hv]
    exact DFunLike.congr_fun e p
  have unique' (f : R[X] →ₐ[k] R[X]) (h : ∀ p : R[X], f (ρ p) = ρ p) :
      f = AlgHom.id k _ := by
    have hc (r : R) : f (Polynomial.C r) = Polynomial.C r := by
      simpa only [rC] using h (Polynomial.C r)
    apply ext' _ _ hc
    change f Polynomial.X = Polynomial.X
    apply mul_left_cancel₀ (show (Polynomial.C a : R[X]) ≠ 0 by simpa using ha)
    simpa only [rX, map_mul, hc] using h Polynomial.X
  have hai : σ.symm (Polynomial.C a) = Polynomial.C a := by
    apply σ.injective
    rw [AlgEquiv.apply_symm_apply, haσ]
  have hXi : σ.symm Polynomial.X = Polynomial.X + Polynomial.C a * σ.symm q := by
    have e := congrArg σ.symm hXσ
    rw [AlgEquiv.symm_apply_apply, map_sub, map_mul, hai] at e
    linear_combination -e
  let G := Polynomial.X - ρ q
  let H := Polynomial.X + ρ (σ.symm q)
  have nf := natural σ.toAlgHom G haσ (by
    change Polynomial.C a * (Polynomial.X - ρ q) = ρ (σ Polynomial.X)
    rw [hXσ, map_sub, rX, map_mul, rC, mul_sub])
  have ni := natural σ.symm.toAlgHom H hai (by
    change Polynomial.C a * (Polynomial.X + ρ (σ.symm q)) = ρ (σ.symm Polynomial.X)
    rw [hXi, map_add, rX, map_mul, rC, mul_add])
  refine ⟨AlgEquiv.ofAlgHom (L σ.toAlgHom G) (L σ.symm.toAlgHom H)
    (unique' _ ?_) (unique' _ ?_), lX _ _⟩
  · intro p
    change L σ.toAlgHom G (L σ.symm.toAlgHom H (ρ p)) = ρ p
    rw [ni, nf]
    exact congrArg ρ (σ.apply_symm_apply p)
  · intro p
    change L σ.symm.toAlgHom H (L σ.toAlgHom G (ρ p)) = ρ p
    rw [nf, ni]
    exact congrArg ρ (σ.symm_apply_apply p)
```
