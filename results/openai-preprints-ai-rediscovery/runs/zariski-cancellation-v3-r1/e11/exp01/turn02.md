```lean
namespace AffineFlow

noncomputable def transported {A R : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] (e : Polynomial A ≃ₐ[ℂ] R) (u : R) : R :=
  e (Polynomial.derivative (e.symm u))

theorem descend_other_slice {A B R : Type}
    [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [HasUniqueDiv A]
    (e : Polynomial A ≃ₐ[ℂ] R) (E : R ≃ₐ[ℂ] Polynomial B) (u : R)
    (hu : transported e u = 1) (hE : E u = Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] B) := by
  let p := e.symm u - Polynomial.X
  have hd : Polynomial.derivative (e.symm u) = 1 := by
    apply e.injective
    simpa [transported] using hu
  have hp : Polynomial.derivative p = 0 := by
    simp [p, Polynomial.derivative_sub, hd]
  let a := p.coeff 0
  have hc : e.symm u - Polynomial.X = Polynomial.C a :=
    Polynomial.eq_C_of_derivative_eq_zero hp
  have hs : Polynomial.X + Polynomial.C a = e.symm u := by linear_combination -hc
  let T := (Polynomial.algEquivAevalXAddC a).restrictScalars ℂ
  apply qc_descend ((T.trans e).trans E)
  change E (e (Polynomial.algEquivAevalXAddC a Polynomial.X)) = Polynomial.X
  rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X, hs, e.apply_symm_apply, hE]

abbrev K := Polynomial ℂ

def rowIdeal {V : Type} [AddCommGroup V] [Module K V] (N : V →ₗ[K] V) (b : V) :
    Ideal K where
  carrier := {z | ∃ l : V →ₗ[K] K, (∀ v, l (N v) = 0) ∧ l b = z}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, by simp [hf, hg], by simp⟩
  smul_mem' := by
    rintro r x ⟨f, hf, rfl⟩
    exact ⟨r • f, by simp [hf], by simp⟩

theorem rowIdeal_eq_top_iff {V : Type} [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) (b : V) :
    rowIdeal N b = ⊤ ↔ ∃ l : V →ₗ[K] K, (∀ v, l (N v) = 0) ∧ l b = 1 := by
  change rowIdeal N b = ⊤ ↔ (1 : K) ∈ rowIdeal N b
  exact Ideal.eq_top_iff_one

theorem row_bezout {V : Type} [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) (b : V)
    (h : ∀ c : ℂ, ∃ l : V →ₗ[K] K, (∀ v, l (N v) = 0) ∧ (l b).eval c ≠ 0) :
    ∃ l : V →ₗ[K] K, (∀ v, l (N v) = 0) ∧ l b = 1 := by
  let I := rowIdeal N b
  obtain ⟨p, hp⟩ : ∃ p : K, I = Ideal.span {p} :=
    (IsPrincipalIdealRing.principal I).principal
  have hn (c : ℂ) : p.eval c ≠ 0 := by
    obtain ⟨l, hl, hne⟩ := h c
    have hm : l b ∈ I := ⟨l, hl, rfl⟩
    rw [hp, Ideal.mem_span_singleton] at hm
    obtain ⟨q, hq⟩ := hm
    intro hz
    exact hne (by rw [hq, Polynomial.eval_mul, hz, zero_mul])
  have hd : p.degree = 0 := by
    by_contra hh
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p hh
    exact hn c hc
  apply (rowIdeal_eq_top_iff N b).mp
  change I = ⊤
  rw [hp, Ideal.span_singleton_eq_top]
  have hC := Polynomial.eq_C_of_natDegree_eq_zero
    (show p.natDegree = 0 by simp [Polynomial.natDegree, hd])
  have hn0 : p.coeff 0 ≠ 0 := by simpa only [Polynomial.eval_zero] using hn 0
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hn0).map Polynomial.C

end AffineFlow

#check Module.Basis.SmithNormalForm
#check Module.Basis.SmithNormalForm.coeffs
#check Module.Basis.SmithNormalForm.bM
#check Module.Basis.SmithNormalForm.bN
#check Module.Basis.SmithNormalForm.a
#check Module.Basis.SmithNormalForm.sn
#check Matrix.adjugate_mul
#check Matrix.det_fromBlocks₁₁
#check Matrix.det_succ_row_zero
#check Matrix.rank_eq_zero
#check Matrix.exists_submatrix_rank
#check SymmetricAlgebra.equivMvPolynomial_apply_ι
#check Module.finBasisOfFinrankEq
#check Module.Basis.prod
#check Module.Basis.reindex
#check LinearMap.finrank_range_add_finrank_ker
#check MvPolynomial.finSuccEquiv_X_zero
#check MvPolynomial.uniqueAlgEquiv
#check MvPolynomial.sumAlgEquiv
```
