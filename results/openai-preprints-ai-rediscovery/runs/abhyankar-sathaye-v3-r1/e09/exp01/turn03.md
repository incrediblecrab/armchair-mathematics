```lean
open scoped Polynomial

theorem se_pair_independent_of_no_relation
    {K L : Type*} [Field K] [Field L] [Algebra K L] (s h : L)
    (hrel : ∀ (I : Finset ℕ) (p : ℕ → K[X]),
      (∑ i ∈ I, Polynomial.aeval s (p i) * h^i) = 0 → ∀ i ∈ I, p i = 0) :
    AlgebraicIndependent K (![s, h] : Fin 2 → L) := by
  classical
  let R := MvPolynomial (Fin 2) K
  let f : R →ₐ[K] (K[X])[X] :=
    MvPolynomial.aeval ![Polynomial.C (Polynomial.X : K[X]), Polynomial.X]
  let g : (K[X])[X] →ₐ[K] R :=
    Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : R))
      (MvPolynomial.X (1 : Fin 2)) (fun _ => Commute.all _ _)
  let E : (K[X])[X] →ₐ[K] L :=
    Polynomial.eval₂AlgHom (Polynomial.aeval s : K[X] →ₐ[K] L) h (fun _ => Commute.all _ _)
  have f0 : f (MvPolynomial.X 0) = Polynomial.C (Polynomial.X : K[X]) :=
    MvPolynomial.aeval_X _ _
  have f1 : f (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.aeval_X _ _
  have sec : g.comp f = AlgHom.id K R := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (f (MvPolynomial.X i)) = MvPolynomial.X i
    fin_cases i
    · rw [f0]
      simp [g, Polynomial.eval₂AlgHom_apply]
    · rw [f1]
      simp [g, Polynomial.eval₂AlgHom_apply]
  have injf : Function.Injective f := by
    have hg (x : R) : g (f x) = x := DFunLike.congr_fun sec x
    intro p q hpq
    exact (hg p).symm.trans ((congrArg g hpq).trans (hg q))
  have eval_eq : E.comp f = MvPolynomial.aeval (![s, h] : Fin 2 → L) := by
    apply MvPolynomial.algHom_ext
    intro i
    change E (f (MvPolynomial.X i)) = MvPolynomial.aeval (![s,h] : Fin 2 → L) (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X]
    fin_cases i
    · change E (f (MvPolynomial.X 0)) = s
      rw [f0]
      simp [E, Polynomial.eval₂AlgHom_apply]
    · change E (f (MvPolynomial.X 1)) = h
      rw [f1]
      simp [E, Polynomial.eval₂AlgHom_apply]
  have injE : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro p hp
    have he : (∑ i ∈ p.support, Polynomial.aeval s (p.coeff i) * h^i) = 0 := by
      simpa only [E, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_eq_sum,
        Polynomial.sum_def] using hp
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi : i ∈ p.support
    · exact hrel p.support p.coeff he i hi
    · simpa using hi
  change Function.Injective (MvPolynomial.aeval (![s,h] : Fin 2 → L) : R →ₐ[K] L)
  rw [← eval_eq]
  exact injE.comp injf

theorem se_curve_forbids_relation_free
    {K L : Type} [Field K] [Field L] [Algebra K L]
    (hd : Algebra.trdeg K L ≤ 1) (s h : L) :
    ¬ (∀ (I : Finset ℕ) (p : ℕ → K[X]),
      (∑ i ∈ I, Polynomial.aeval s (p i) * h^i) = 0 → ∀ i ∈ I, p i = 0) := by
  intro hr
  have hi := se_pair_independent_of_no_relation s h hr
  have hc : (2 : Cardinal) ≤ Algebra.trdeg K L := by
    first
    | simpa using hi.cardinalMk_le_trdeg
    | simpa using hi.lift_cardinalMk_le_trdeg
  have hf : (2 : ℕ) ≤ 1 := by exact_mod_cast (hc.trans hd)
  omega

theorem se_jordan_ratio_slice
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (D : Derivation K L L) {u v μ : L} (hv : v ≠ 0)
    (hu : D u = μ*u + v) (he : D v = μ*v) : D (u / v) = 1 := by
  apply mul_left_cancel₀ hv
  calc
    v * D (u / v) = D ((u / v) * v) - (u / v) * D v := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    _ = v * 1 := by
      rw [div_mul_cancel₀ _ hv, hu, he]
      field_simp [hv] <;> ring
```
