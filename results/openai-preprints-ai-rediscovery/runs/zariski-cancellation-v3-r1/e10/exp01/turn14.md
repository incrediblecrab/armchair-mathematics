```lean
namespace SplitPlane

open MvPolynomial

abbrev R := MvPolynomial (Fin 2) ℂ
abbrev Param := R →ₐ[ℂ] Polynomial ℂ

private noncomputable def slideHom (i j : Fin 2) (c : ℂ) (k : ℕ) : R →ₐ[ℂ] R :=
  aeval fun t => if t = i then X t + C c * X j ^ k else X t

private theorem slideHom_X (i j t : Fin 2) (c : ℂ) (k : ℕ) :
    slideHom i j c k (X t) = if t = i then X t + C c * X j ^ k else X t :=
  aeval_X _ _

private theorem slideInv (i j : Fin 2) (hij : i ≠ j) (c : ℂ) (k : ℕ) :
    (slideHom i j c k).comp (slideHom i j (-c) k) = AlgHom.id ℂ R := by
  apply MvPolynomial.algHom_ext
  intro t
  change slideHom i j c k (slideHom i j (-c) k (X t)) = X t
  by_cases ht : t = i
  · subst t
    have hc : slideHom i j c k (C (-c)) = C (-c) := (slideHom i j c k).commutes _
    simp [slideHom_X, hc, hij.symm]
  · simp [slideHom_X, ht]

noncomputable def slide (i j : Fin 2) (hij : i ≠ j) (c : ℂ) (k : ℕ) : R ≃ₐ[ℂ] R :=
  AlgEquiv.ofAlgHom (slideHom i j c k) (slideHom i j (-c) k)
    (slideInv i j hij c k) (by simpa only [neg_neg] using slideInv i j hij (-c) k)

theorem slide_X (i j t : Fin 2) (hij : i ≠ j) (c : ℂ) (k : ℕ) :
    slide i j hij c k (X t) = if t = i then X t + C c * X j ^ k else X t :=
  slideHom_X _ _ _ _ _

open Polynomial in
theorem lower_degree {p q : Polynomial ℂ} (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (hd : q.natDegree ∣ p.natDegree) :
    ∃ (c : ℂ) (k : ℕ), (p + Polynomial.C c * q ^ k).natDegree < p.natDegree := by
  obtain ⟨k, hk⟩ := hd
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  let c := p.leadingCoeff / q.leadingCoeff ^ k
  have hq' : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hc : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) (pow_ne_zero _ hq')
  have hdeg : (Polynomial.C c * q ^ k).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_pow, hk, Nat.mul_comm]
  have hlc : (Polynomial.C c * q ^ k).leadingCoeff = p.leadingCoeff := by
    simp [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, c, hq']
  refine ⟨-c, k, ?_⟩
  rw [map_neg, neg_mul, ← sub_eq_add_neg]
  exact?

end SplitPlane

#check Polynomial.natDegree_sub_lt
#check Polynomial.degree_sub_lt
#check Polynomial.coeff_natDegree
#check Polynomial.eq_C_of_natDegree_eq_zero
#check MvPolynomial.irreducible_X
#check MvPolynomial.totalDegree_mul_of_isDomain
```
