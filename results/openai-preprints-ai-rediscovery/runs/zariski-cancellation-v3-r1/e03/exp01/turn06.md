```lean
open MvPolynomial

private theorem plane_exponent {σ B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (f : MvPolynomial σ B) (j : σ) (hj : pderiv j f = 0)
    (d : σ →₀ ℕ) (hd : d ∈ f.support) : d j = 0 := by
  classical
  by_contra hn
  let m := d - Finsupp.single j 1
  have he : m + Finsupp.single j 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hc := congrArg (fun a : MvPolynomial σ B => a.coeff m) hj
  change ((pderiv j) f).coeff m = 0 at hc
  rw [coeff_pderiv, he] at hc
  apply (mem_support_iff.mp hd)
  calc
    f.coeff d = f.coeff d * (((m j : B) + 1) * u (m j)) := by
      rw [mul_comm ((m j : B) + 1), hu, mul_one]
    _ = 0 := by rw [← mul_assoc, hc, zero_mul]

private theorem plane_const {σ B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (f : MvPolynomial σ B) (hf : ∀ j, pderiv j f = 0) :
    f = C (f.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d
    simp
  · have hc : f.coeff d = 0 := by
      by_contra hn
      exact hd (Finsupp.ext fun j => plane_exponent u hu f j (hf j) d (mem_support_iff.mpr hn))
    simp [hc, hd, Ne.symm hd]

example {σ B : Type*} [CommRing B] [IsDomain B] (p g : MvPolynomial σ B)
    (hp : p ≠ 0) (hg : g ≠ 0) :
    (p * g).totalDegree = p.totalDegree + g.totalDegree := by exact?

#check MvPolynomial.totalDegree_finsetSum
#check MvPolynomial.totalDegree_monomial
#check MvPolynomial.le_totalDegree
#check MvPolynomial.totalDegree_pderiv_lt
#check Polynomial.derivative_monomial
#check Polynomial.derivative_surjective
#check Polynomial.aeval_def
#check MvPolynomial.C_apply
```
