```lean
open scoped Classical

noncomputable def walkVisits {I K : Type} [Fintype K] (v : K → I) : I →₀ ℕ :=
  ∑ k, Finsupp.single (v k) 1

theorem walkVisits_apply {I K : Type} [Fintype K] (v : K → I) (i : I) :
    walkVisits v i = ∑ k, if v k = i then 1 else 0 := by
  classical
  unfold walkVisits
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [hk, Finsupp.add_apply, ih, Finsupp.single_apply]

theorem walkVisits_eq_iff {I : Type} [Fintype I] (v : I → I) :
    walkVisits v = walkVisits (id : I → I) ↔ Function.Surjective v := by
  classical
  constructor
  · intro h i
    by_contra hn
    have hi (k : I) : v k ≠ i := fun hk => hn ⟨k, hk⟩
    have he := congrArg (fun d : I →₀ ℕ => d i) h
    simp [walkVisits_apply, hi] at he
  · intro h
    let e := Equiv.ofBijective v (Finite.surjective_iff_bijective.mp h)
    exact e.sum_comp (fun i : I => Finsupp.single i (1 : ℕ))

theorem walk_mark_monomial {I K A : Type} [Fintype K] [CommSemiring A] (v : K → I) :
    (∏ k, (X (v k) : MvPolynomial I A)) = monomial (walkVisits v) 1 := by
  classical
  unfold walkVisits
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, ih]
    change monomial (Finsupp.single (v k) 1) (1 : A) * _ = _
    rw [MvPolynomial.monomial_mul, one_mul]

theorem walk_mark_coeff {I A : Type} [Fintype I] [CommSemiring A] (v : I → I) (a : A) :
    (C a * ∏ k, (X (v k) : MvPolynomial I A)).coeff (walkVisits (id : I → I)) =
      if Function.Surjective v then a else 0 := by
  classical
  rw [walk_mark_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, walkVisits_eq_iff]

theorem walk_sum_perm {I A : Type} [Fintype I] [AddCommMonoid A] (f : (I → I) → A) :
    (∑ v : I → I, if Function.Surjective v then f v else 0) =
      ∑ σ : Equiv.Perm I, f σ := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij'
    (fun v hv => Equiv.ofBijective v (Finite.surjective_iff_bijective.mp (Finset.mem_filter.mp hv).2))
    (fun σ _ => (σ : I → I))
  · intro v hv
    exact Finset.mem_univ _
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
  · intro v hv
    rfl
  · intro σ _
    ext i
    rfl
  · intro v hv
    rfl

theorem walk_coeff_eq_perm {I A : Type} [Fintype I] [CommSemiring A] (f : (I → I) → A) :
    (∑ v : I → I, C (f v) * ∏ k, (X (v k) : MvPolynomial I A)).coeff
      (walkVisits (id : I → I)) = ∑ σ : Equiv.Perm I, f σ := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp_rw [walk_mark_coeff]
  exact walk_sum_perm f

#check Finset.sum_bij'
#check MvPolynomial.totalDegree_sum
#check MvPolynomial.totalDegree_prod
#check MvPolynomial.totalDegree_mul
#check MvPolynomial.totalDegree_sub
#check MvPolynomial.aeval_X
#check MvPolynomial.aeval_C
#check MvPolynomial.totalDegree_C
#check MvPolynomial.totalDegree_X
```
