```lean
open MvPolynomial
open scoped BigOperators

structure FiberChart {R σ τ : Type*} [CommRing R] (F : MvPolynomial σ R) where
  a : σ → MvPolynomial τ R
  b : τ → MvPolynomial σ R
  H : σ → MvPolynomial σ R
  vanish : bind₁ a F = 0
  leftInv : ∀ j, bind₁ a (b j) = X j
  rightMod : ∀ i, X i - bind₁ b (a i) = F * H i

noncomputable def FiberChart.baseChange {R S σ τ : Type*} [CommRing R] [CommRing S]
    {F : MvPolynomial σ R} (c : FiberChart (τ := τ) F) (f : R →+* S) :
    FiberChart (τ := τ) (map f F) where
  a i := map f (c.a i)
  b j := map f (c.b j)
  H i := map f (c.H i)
  vanish := by simpa only [← map_bind₁, c.vanish, map_zero]
  leftInv j := by rw [← map_bind₁, c.leftInv, map_X]
  rightMod i := by
    simpa only [map_sub, map_X, map_bind₁, map_mul] using congrArg (map f) (c.rightMod i)

noncomputable def FiberChart.coeffSet {R σ τ : Type*} [CommRing R] [Fintype σ] [Fintype τ]
    {F : MvPolynomial σ R} (c : FiberChart (τ := τ) F) : Finset R := by
  classical
  exact F.coeffs ∪ ((Finset.univ.biUnion fun i => (c.a i).coeffs) ∪
    ((Finset.univ.biUnion fun j => (c.b j).coeffs) ∪
     (Finset.univ.biUnion fun i => (c.H i).coeffs)))

theorem FiberChart.descend {R σ τ : Type*} [CommRing R] [Fintype σ] [Fintype τ]
    {F : MvPolynomial σ R} (c : FiberChart (τ := τ) F) (A : Subalgebra ℤ R)
    (hA : ∀ x ∈ c.coeffSet, x ∈ A) :
    ∃ F' : MvPolynomial σ A, map A.val F' = F ∧ Nonempty (FiberChart (τ := τ) F') := by
  classical
  have liftP {ι : Type*} (P : MvPolynomial ι R) (hP : P.coeffs ⊆ c.coeffSet) :
      ∃ P' : MvPolynomial ι A, map A.val P' = P := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    exact ⟨⟨x, hA x (hP hx)⟩, rfl⟩
  obtain ⟨F', hF'⟩ := liftP F (by intro x hx; simp [coeffSet, hx])
  have la (i : σ) := liftP (c.a i) (by
    intro x hx
    simp only [coeffSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl ⟨i, hx⟩))
  have lb (j : τ) := liftP (c.b j) (by
    intro x hx
    simp only [coeffSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inl ⟨j, hx⟩)))
  have lH (i : σ) := liftP (c.H i) (by
    intro x hx
    simp only [coeffSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr ⟨i, hx⟩)))
  choose a ha using la
  choose b hb using lb
  choose H hH using lH
  have inj (ι : Type*) : Function.Injective (map (σ := ι) A.val) :=
    map_injective _ Subtype.val_injective
  refine ⟨F', hF', ⟨⟨a, b, H, inj τ ?_, fun j => inj τ ?_, fun i => inj σ ?_⟩⟩⟩
  · simpa only [map_bind₁, ha, hF', map_zero] using c.vanish
  · simpa only [map_bind₁, ha, hb, map_X] using c.leftInv j
  · simpa only [map_sub, map_X, map_bind₁, ha, hb, map_mul, hF', hH] using c.rightMod i

theorem scalar_eval_of_degree_dvd {R σ : Type*} [CommRing R] [Fintype σ]
    (F : MvPolynomial σ R) {p : ℕ} (hdeg : ∀ d ∈ F.support, p ∣ ∑ i, d i)
    {z : R} (hz : z ^ p = 1) (v : σ → R) :
    aeval (fun i => z * v i) F = aeval v F := by
  classical
  simp only [aeval_eq_eval, eval_eq']
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨k, hk⟩ := hdeg d hd
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk, pow_mul, hz,
    one_pow, one_mul]

#check MvPolynomial.support_map_subset
#check MvPolynomial.support_map_of_injective
#check MvPolynomial.coeff_map
#check MvPolynomial.mem_support_iff
#check Equiv.subtypeEquivRight
```
