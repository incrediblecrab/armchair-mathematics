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
  simp only [Ideal.eq_top_iff_one]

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
  have hn0 := hn 0
  rw [hC, Polynomial.eval_C] at hn0
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hn0).map Polynomial.C

abbrev Vec (m : ℕ) := Fin m → K

def testMatrix {m r : ℕ} (I : Fin (r+1) → Fin m) (u : Fin r → Vec m) (v : Vec m) :
    Matrix (Fin (r+1)) (Fin (r+1)) K :=
  fun i j => Fin.cases (v (I j)) (fun k => u k (I j)) i

noncomputable def minorRow {m r : ℕ} (I : Fin (r+1) → Fin m) (u : Fin r → Vec m) :
    Vec m →ₗ[K] K :=
  ∑ j : Fin (r+1), ((-1 : K) ^ j.val *
    ((testMatrix I u 0).submatrix Fin.succ j.succAbove).det) • LinearMap.proj (I j)

theorem minorRow_apply {m r : ℕ} (I : Fin (r+1) → Fin m) (u : Fin r → Vec m) (v : Vec m) :
    minorRow I u v = (testMatrix I u v).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [minorRow, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.proj_apply]
  apply Finset.sum_congr rfl
  intro j _
  have he : (testMatrix I u 0).submatrix Fin.succ j.succAbove =
      (testMatrix I u v).submatrix Fin.succ j.succAbove := by
    ext x y
    simp [testMatrix, Matrix.submatrix]
  rw [he]
  simp [testMatrix, mul_right_comm]

theorem row_of_constant_rank_minors {m r : ℕ} (N : Vec m →ₗ[K] Vec m) (b : Vec m)
    (hupper : ∀ (I : Fin (r+1) → Fin m) (w : Fin r → Vec m) (v : Vec m),
      (testMatrix I (fun j => N (w j)) (N v)).det = 0)
    (haug : ∀ c : ℂ, ∃ (I : Fin (r+1) → Fin m) (w : Fin r → Vec m),
      ((testMatrix I (fun j => N (w j)) b).det).eval c ≠ 0) :
    ∃ l : Vec m →ₗ[K] K, (∀ v, l (N v) = 0) ∧ l b = 1 := by
  apply row_bezout
  intro c
  obtain ⟨I, w, hw⟩ := haug c
  refine ⟨minorRow I (fun j => N (w j)), fun v => ?_, ?_⟩
  · rw [minorRow_apply, hupper]
  · rwa [minorRow_apply]

noncomputable def splitOff {V : Type} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] K) (u : V) (hu : f u = 1) : V ≃ₗ[K] K × f.ker where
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

end AffineFlow

#check SymmetricAlgebra.equivMvPolynomial_symm_apply_X
#check SymmetricAlgebra.equivMvPolynomial_ι
#check SymmetricAlgebra.equivMvPolynomial_symm_X
#check Module.Basis.singleton
#check LinearEquiv.finrank_eq
#check Module.finrank_pi
#check Pi.basisFun
#check finSuccEquiv
#check finSumFinEquiv
#check Module.Basis.sum_repr
#check Module.Basis.equiv
#check Ideal.eq_top_iff_one
```
