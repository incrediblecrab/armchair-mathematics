```lean
namespace AffineChart

abbrev K := Polynomial ℂ
abbrev V (m : ℕ) := Fin m → K
abbrev S (m : ℕ) := MvPolynomial (Fin m) K

noncomputable def splitOff {W : Type} [AddCommGroup W] [Module K W]
    (f : W →ₗ[K] K) (u : W) (hu : f u = 1) : W ≃ₗ[K] K × f.ker where
  toFun v := (f v, ⟨v - f v • u, by simp [LinearMap.mem_ker, hu]⟩)
  invFun p := p.2.val + p.1 • u
  left_inv v := sub_add_cancel _ _
  right_inv := by
    rintro ⟨a, v⟩
    have hz : f v.val = 0 := v.property
    apply Prod.ext
    · simp [hu, hz]
    · apply Subtype.ext
      simp [hu, hz]
  map_add' v w := by
    apply Prod.ext
    · exact map_add f v w
    · apply Subtype.ext
      change v + w - f (v+w) • u = (v - f v • u) + (w - f w • u)
      rw [map_add, add_smul]
      abel
  map_smul' a v := by
    apply Prod.ext
    · exact map_smul f a v
    · apply Subtype.ext
      change a • v - f (a • v) • u = a • (v - f v • u)
      rw [map_smul, smul_sub, smul_eq_mul, mul_smul]

theorem basis_first {m : ℕ} {W : Type} [AddCommGroup W] [Module K W]
    (b : Module.Basis (Fin (m+1)) K W)
    (f : W →ₗ[K] K) (u : W) (hu : f u = 1) :
    ∃ B : Module.Basis (Fin (m+1)) K W, B 0 = u := by
  classical
  letI : Module.Free K W := Module.Free.of_basis b
  letI : Module.Finite K W := Module.Finite.of_basis b
  let Q := splitOff f u hu
  have hd := Q.finrank_eq
  have hw := b.equivFun.finrank_eq
  rw [Module.finrank_pi, Fintype.card_fin] at hw
  rw [hw, Module.finrank_prod, Module.finrank_self] at hd
  have hdim : Module.finrank K f.ker = m := by omega
  let B₀ := Module.Basis.singleton (Fin 1) K
  let B₁ := Module.finBasisOfFinrankEq (M := f.ker) hdim
  let θ : Fin 1 ⊕ Fin m ≃ Fin (m+1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
  have hj : θ (Sum.inl 0) = 0 := by apply Fin.ext; rfl
  refine ⟨(((B₀.prod B₁).map Q.symm).reindex θ), ?_⟩
  rw [← hj, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply]
  have hprod : (B₀.prod B₁) (Sum.inl 0) = ((1 : K), (0 : f.ker)) := by
    simp [B₀, Module.Basis.prod_apply]
  rw [hprod]
  change (0 : f.ker).val + (1 : K) • u = u
  simp

noncomputable def lin {m : ℕ} : Module.Dual K (V m) →ₗ[K] S m :=
  (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin m)).dualBasis).toAlgHom.toLinearMap.comp
    (SymmetricAlgebra.ι K _)

theorem row_coordinate {m : ℕ} (f : Module.Dual K (V (m+1)))
    (b : V (m+1)) (h : f b = 1) :
    ∃ E : S (m+1) ≃ₐ[ℂ] Polynomial (S m), E (lin f) = Polynomial.X := by
  let g : Module.Dual K (V (m+1)) →ₗ[K] K :=
    { toFun := fun l => l b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨B, hB⟩ := basis_first (Pi.basisFun K (Fin (m+1))).dualBasis g f h
  let std := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin (m+1))).dualBasis
  let newB := SymmetricAlgebra.equivMvPolynomial B
  let T := (std.symm.trans newB).trans (MvPolynomial.finSuccEquiv K m)
  refine ⟨T.restrictScalars ℂ, ?_⟩
  change MvPolynomial.finSuccEquiv K m (newB (std.symm (std (SymmetricAlgebra.ι K _ f)))) = _
  rw [std.symm_apply_apply, ← hB, ← SymmetricAlgebra.equivMvPolynomial_symm_X B]
  rw [newB.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]

noncomputable def flatten (m : ℕ) : S m ≃ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ :=
  ((MvPolynomial.mapAlgEquiv (Fin m) (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm).trans
    (MvPolynomial.sumAlgEquiv ℂ (Fin m) (Fin 1)).symm).trans
    (MvPolynomial.renameEquiv ℂ finSumFinEquiv)

theorem derivative_zero_constant {A : Type} [CommRing A] [Algebra ℂ A]
    (p : Polynomial A) (hp : Polynomial.derivative p = 0) :
    p = Polynomial.C (p.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hu : IsUnit ((n+1 : ℕ) : A) := by
      have hh : IsUnit ((n+1 : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
      simpa using hh.map (algebraMap ℂ A)
    have hc := congrArg (fun q : Polynomial A => q.coeff n) hp
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hz : p.coeff (n+1) = 0 := by
      rcases hu with ⟨u, hu⟩
      first
      | rw [← hu] at hc
        simpa using (congrArg (fun a : A => a * (↑u⁻¹ : A)) hc)
      | push_cast at hu
        rw [← hu] at hc
        simpa [mul_assoc] using (congrArg (fun a : A => a * (↑u⁻¹ : A)) hc)
      | rw [← hu] at hc
        simpa [mul_assoc] using (congrArg (fun a : A => a * (↑u⁻¹ : A)) hc)
    simp [hz]

theorem affine_row_cancels {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (e : Polynomial A ≃ₐ[ℂ] S (m+1))
    (N : V (m+1) →ₗ[K] V (m+1)) (b : V (m+1))
    (hD : ∀ l : Module.Dual K (V (m+1)),
      e (Polynomial.derivative (e.symm (lin l))) = lin (l.comp N) + MvPolynomial.C (l b))
    (f : Module.Dual K (V (m+1))) (hf : ∀ v, f (N v) = 0) (hb : f b = 1) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ) := by
  have hn : f.comp N = 0 := LinearMap.ext hf
  have hd : Polynomial.derivative (e.symm (lin f)) = 1 := by
    apply e.injective
    rw [hD, hn, hb, map_zero, map_one, zero_add, map_one]
  let p := e.symm (lin f) - Polynomial.X
  have hp : Polynomial.derivative p = 0 := by simp [p, Polynomial.derivative_sub, hd]
  let a := p.coeff 0
  have hc : e.symm (lin f) - Polynomial.X = Polynomial.C a := derivative_zero_constant p hp
  have hs : Polynomial.X + Polynomial.C a = e.symm (lin f) := by linear_combination -hc
  obtain ⟨E, hE⟩ := row_coordinate f b hb
  let T := (Polynomial.algEquivAevalXAddC a).restrictScalars ℂ
  have ht : ((T.trans e).trans E) Polynomial.X = Polynomial.X := by
    change E (e (Polynomial.algEquivAevalXAddC a Polynomial.X)) = Polynomial.X
    rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X, hs, e.apply_symm_apply, hE]
  obtain ⟨F⟩ := qc_descend _ ht
  exact ⟨F.trans (flatten m)⟩

end AffineChart
```
