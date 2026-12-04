```lean
namespace AffineChart

open MvPolynomial
noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

abbrev K := Polynomial ℂ
abbrev V (m : ℕ) := Fin m → K
abbrev S (m : ℕ) := MvPolynomial (Fin m) K

def D {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (e : Polynomial A ≃ₐ[ℂ] S m) (p : S m) : S m :=
  e (Polynomial.derivative (e.symm p))

def rowIdeal {W : Type} [AddCommGroup W] [Module K W] (N : W →ₗ[K] W) (b : W) :
    Ideal K where
  carrier := {z | ∃ l : W →ₗ[K] K, (∀ v, l (N v) = 0) ∧ l b = z}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, by simp [hf, hg], by simp⟩
  smul_mem' := by
    rintro r x ⟨f, hf, rfl⟩
    exact ⟨r • f, by simp [hf], by simp⟩

theorem rowIdeal_eq_top_iff {W : Type} [AddCommGroup W] [Module K W]
    (N : W →ₗ[K] W) (b : W) :
    rowIdeal N b = ⊤ ↔ ∃ l : W →ₗ[K] K, (∀ v, l (N v) = 0) ∧ l b = 1 := by
  change rowIdeal N b = ⊤ ↔ (1 : K) ∈ rowIdeal N b
  simp only [Ideal.eq_top_iff_one]

theorem row_bezout {W : Type} [AddCommGroup W] [Module K W]
    (N : W →ₗ[K] W) (b : W)
    (h : ∀ c : ℂ, ∃ l : W →ₗ[K] K, (∀ v, l (N v) = 0) ∧ (l b).eval c ≠ 0) :
    ∃ l : W →ₗ[K] K, (∀ v, l (N v) = 0) ∧ l b = 1 := by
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

def splitOff {W : Type} [AddCommGroup W] [Module K W]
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
  let B₁ := Module.finBasisOfFinrankEq K f.ker hdim
  let θ : Fin 1 ⊕ Fin m ≃ Fin (m+1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
  have hj : θ (Sum.inl 0) = 0 := by apply Fin.ext; rfl
  have hprod : (B₀.prod B₁) (Sum.inl 0) = ((1 : K), (0 : f.ker)) := by
    first
    | (simp [B₀]; done)
    | (simp [B₀, Module.Basis.prod_apply]; done)
    | (simp [B₀, Module.Basis.prod, Module.Basis.singleton]; done)
  refine ⟨(((B₀.prod B₁).map Q.symm).reindex θ), ?_⟩
  rw [← hj, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply, hprod]
  change (0 : f.ker).val + (1 : K) • u = u
  simp

def stdBasis (m : ℕ) : Module.Basis (Fin m) K (Module.Dual K (V m)) :=
  (Pi.basisFun K (Fin m)).dualBasis

def lin {m : ℕ} : Module.Dual K (V m) →ₗ[K] S m :=
  (SymmetricAlgebra.equivMvPolynomial (stdBasis m)).toAlgHom.toLinearMap.comp
    (SymmetricAlgebra.ι K _)

theorem lin_basis {m : ℕ} (i : Fin m) : lin (stdBasis m i) = X i := by
  change (SymmetricAlgebra.equivMvPolynomial (stdBasis m))
    (SymmetricAlgebra.ι K _ (stdBasis m i)) = X i
  rw [← SymmetricAlgebra.equivMvPolynomial_symm_X (stdBasis m) i, AlgEquiv.apply_symm_apply]

def evRow {m : ℕ} (b : V m) : Module.Dual K (V m) →ₗ[K] K where
  toFun l := l b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atVec {m : ℕ} (v : V m) : S m →ₐ[K] K :=
  MvPolynomial.aeval (fun i => stdBasis m i v)

theorem atVec_lin {m : ℕ} (v : V m) (l : Module.Dual K (V m)) :
    atVec v (lin l) = l v := by
  have he : (atVec v).toLinearMap.comp (lin (m := m)) = evRow v := by
    apply (stdBasis m).ext
    intro i
    change atVec v (lin (stdBasis m i)) = stdBasis m i v
    rw [lin_basis]
    exact MvPolynomial.aeval_X _ _
  exact congrArg (fun L : Module.Dual K (V m) →ₗ[K] K => L l) he

theorem no_stationary {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (e : Polynomial A ≃ₐ[ℂ] S m) (N : V m →ₗ[K] V m) (b : V m)
    (hC : ∀ a : K, D e (C a) = 0)
    (hD : ∀ l : Module.Dual K (V m), D e (lin l) = lin (l.comp N) + C (l b))
    (v : V m) (c : ℂ) : ∃ l : Module.Dual K (V m), (l (N v + b)).eval c ≠ 0 := by
  by_contra! hh
  let F : S m →+* ℂ := (Polynomial.evalRingHom c).comp (atVec v).toRingHom
  have hX (i : Fin m) : F (D e (X i)) = 0 := by
    rw [← lin_basis i, hD, map_add]
    change (atVec v (lin ((stdBasis m i).comp N))).eval c +
      (atVec v (C (stdBasis m i b))).eval c = 0
    have hc (x : K) : atVec v (C x) = x := (atVec v).commutes x
    rw [atVec_lin, hc]
    simpa only [map_add, Polynomial.eval_add, LinearMap.comp_apply] using hh (stdBasis m i)
  have hall (p : S m) : F (D e p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C k => rw [hC, map_zero]
    | add p q hp hq =>
      have ha : D e (p + q) = D e p + D e q := by simp [D]
      rw [ha, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      have hm : D e (p * X i) = D e p * X i + p * D e (X i) := by
        simp [D, Polynomial.derivative_mul, mul_comm, add_comm]
      rw [hm, map_add, map_mul, map_mul, hp, hX, zero_mul, mul_zero, add_zero]
  have hs : D e (e Polynomial.X) = 1 := by simp [D]
  have hz := hall (e Polynomial.X)
  rw [hs, map_one] at hz
  exact one_ne_zero hz

theorem row_of_generalized_inverse {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (e : Polynomial A ≃ₐ[ℂ] S m) (N M : V m →ₗ[K] V m) (b : V m)
    (hM : ∀ x, N (M (N x)) = N x)
    (hC : ∀ a : K, D e (C a) = 0)
    (hD : ∀ l : Module.Dual K (V m), D e (lin l) = lin (l.comp N) + C (l b)) :
    ∃ f : V m →ₗ[K] K, (∀ v, f (N v) = 0) ∧ f b = 1 := by
  apply row_bezout
  intro c
  obtain ⟨l, hl⟩ := no_stationary e N b hC hD (-(M b)) c
  let Q : V m →ₗ[K] V m := LinearMap.id - N.comp M
  refine ⟨l.comp Q, fun v => ?_, ?_⟩
  · change l (N v - N (M (N v))) = 0
    rw [hM, sub_self, map_zero]
  · change (l (b - N (M b))).eval c ≠ 0
    simpa only [map_neg, sub_eq_add_neg, add_comm] using hl

private theorem basis_chart {m : ℕ} {W : Type} [AddCommGroup W] [Module K W]
    (B B' : Module.Basis (Fin (m+1)) K W) (f : W) (hf : B' 0 = f) :
    ∃ T : S (m+1) ≃ₐ[K] Polynomial (S m),
      T (SymmetricAlgebra.equivMvPolynomial B (SymmetricAlgebra.ι K W f)) =
        Polynomial.X := by
  let old := SymmetricAlgebra.equivMvPolynomial B
  let newB := SymmetricAlgebra.equivMvPolynomial B'
  refine ⟨(old.symm.trans newB).trans (MvPolynomial.finSuccEquiv K m), ?_⟩
  change MvPolynomial.finSuccEquiv K m (newB (old.symm (old (SymmetricAlgebra.ι K W f)))) = _
  rw [old.symm_apply_apply, ← hf, ← SymmetricAlgebra.equivMvPolynomial_symm_X B' 0]
  rw [newB.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]

theorem row_coordinate {m : ℕ} (f : Module.Dual K (V (m+1)))
    (b : V (m+1)) (h : f b = 1) :
    ∃ E : S (m+1) ≃ₐ[ℂ] Polynomial (S m), E (lin f) = Polynomial.X := by
  obtain ⟨B, hB⟩ := basis_first (stdBasis (m+1)) (evRow b) f h
  obtain ⟨T, ht⟩ := basis_chart (stdBasis (m+1)) B f hB
  exact ⟨T.restrictScalars ℂ, ht⟩

def flatten (m : ℕ) : S m ≃ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ :=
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
      push_cast at hu
      rw [← hu] at hc
      simpa [mul_assoc] using (congrArg (fun a : A => a * (↑u⁻¹ : A)) hc)
    simp [hz]

theorem affine_row_cancels {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (e : Polynomial A ≃ₐ[ℂ] S (m+1))
    (N : V (m+1) →ₗ[K] V (m+1)) (b : V (m+1))
    (hD : ∀ l : Module.Dual K (V (m+1)),
      D e (lin l) = lin (l.comp N) + C (l b))
    (f : Module.Dual K (V (m+1))) (hf : ∀ v, f (N v) = 0) (hb : f b = 1) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ) := by
  have hn : f.comp N = 0 := LinearMap.ext hf
  have hd : Polynomial.derivative (e.symm (lin f)) = 1 := by
    apply e.injective
    change D e (lin f) = e 1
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

theorem cancellation_of_generalized_inverse {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}
    (e : Polynomial A ≃ₐ[ℂ] S (m+1)) (N M : V (m+1) →ₗ[K] V (m+1)) (b : V (m+1))
    (hM : ∀ x, N (M (N x)) = N x)
    (hC : ∀ a : K, D e (C a) = 0)
    (hD : ∀ l : Module.Dual K (V (m+1)), D e (lin l) = lin (l.comp N) + C (l b)) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ) := by
  obtain ⟨f, hf, hb⟩ := row_of_generalized_inverse e N M b hM hC hD
  exact affine_row_cancels e N b hD f hf hb

end
end AffineChart
```
