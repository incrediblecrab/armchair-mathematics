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
  let e : K[X] →ₐ[K] L := Polynomial.aeval s
  let E : (K[X])[X] →ₐ[K] L :=
    Polynomial.eval₂AlgHom e h (fun _ => Commute.all _ _)
  have f0 : f (MvPolynomial.X 0) = Polynomial.C (Polynomial.X : K[X]) :=
    MvPolynomial.aeval_X _ _
  have f1 : f (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.aeval_X _ _
  have gf0 : g (f (MvPolynomial.X 0)) = MvPolynomial.X 0 := by
    rw [f0]
    simp [g, Polynomial.eval₂AlgHom_apply]
  have gf1 : g (f (MvPolynomial.X 1)) = MvPolynomial.X 1 := by
    rw [f1]
    simp [g, Polynomial.eval₂AlgHom_apply]
  have sec : g.comp f = AlgHom.id K R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact gf0
    · exact gf1
  have injf : Function.Injective f := by
    have hg (x : R) : g (f x) = x := DFunLike.congr_fun sec x
    exact fun x y hxy => (hg x).symm.trans ((congrArg g hxy).trans (hg y))
  have ef0 : E (f (MvPolynomial.X 0)) = s := by
    rw [f0]
    simp [E, e, Polynomial.eval₂AlgHom_apply]
  have ef1 : E (f (MvPolynomial.X 1)) = h := by
    rw [f1]
    simp [E, Polynomial.eval₂AlgHom_apply]
  let a : R →ₐ[K] L := MvPolynomial.aeval (![s,h] : Fin 2 → L)
  have a0 : a (MvPolynomial.X 0) = s := MvPolynomial.aeval_X _ _
  have a1 : a (MvPolynomial.X 1) = h := MvPolynomial.aeval_X _ _
  have eval_eq : E.comp f = a := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact ef0.trans a0.symm
    · exact ef1.trans a1.symm
  have injE : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro p hp
    have he : (∑ i ∈ p.support, e (p.coeff i) * h^i) = 0 := by
      change Polynomial.eval₂ e.toRingHom h p = 0 at hp
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hp
      exact hp
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    by_cases hi : i ∈ p.support
    · exact hrel p.support p.coeff he i hi
    · simpa using hi
  change Function.Injective a
  rw [← eval_eq]
  exact injE.comp injf

theorem se_curve_forbids_relation_free
    {K L : Type} [Field K] [Field L] [Algebra K L]
    (hd : Algebra.trdeg K L ≤ 1) (s h : L) :
    ¬ (∀ (I : Finset ℕ) (p : ℕ → K[X]),
      (∑ i ∈ I, Polynomial.aeval s (p i) * h^i) = 0 → ∀ i ∈ I, p i = 0) := by
  intro hr
  have hi := se_pair_independent_of_no_relation s h hr
  have hc : (2 : Cardinal) ≤ Algebra.trdeg K L := by simpa using hi.cardinalMk_le_trdeg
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
