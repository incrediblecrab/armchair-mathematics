```lean
#check MvPolynomial.coeff_mul
#check MvPolynomial.coeff_sum
#check MvPolynomial.coeff_X
#check MvPolynomial.coeff_C
#check Finsupp.degree
#check Finsupp.degree_single
#check Finset.mem_antidiagonal
#check MvPolynomial.mem_support_iff
#check MvPolynomial.le_totalDegree
#check Finset.sum_subset
#check MvPolynomial.homogeneousComponent_isHomogeneous

section TrLayer
variable {R V : Type} [CommSemiring R]

theorem trLayer_X (v : V) (k : ℕ) :
    homogeneousComponent k (X v : MvPolynomial V R) = if k = 1 then X v else 0 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : m = Finsupp.single v 1
  · subst m
    by_cases hk : k = 1 <;> simp [hk, Ne.symm, coeff_X, eq_comm]
  · by_cases hk : k = 1 <;> simp [hk, coeff_X, hm, Ne.symm hm]

theorem trLayer_C (a : R) (k : ℕ) :
    homogeneousComponent k (C a : MvPolynomial V R) = if k = 0 then C a else 0 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : m = 0
  · subst m
    by_cases hk : k = 0 <;> simp [hk, Ne.symm, coeff_C, eq_comm]
  · by_cases hk : k = 0 <;> simp [hk, coeff_C, hm, Ne.symm hm]

theorem trLayer_mul (p q : MvPolynomial V R) (k : ℕ) :
    homogeneousComponent k (p*q) = ∑ i ∈ Finset.range (k+1),
      homogeneousComponent i p * homogeneousComponent (k-i) q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_sum]
  simp_rw [coeff_mul]
  rw [Finset.sum_comm]
  have deg {ab : (V →₀ ℕ) × (V →₀ ℕ)}
      (h : ab ∈ Finset.antidiagonal m) :
      Finsupp.degree ab.1 + Finsupp.degree ab.2 = Finsupp.degree m := by
    simpa using congrArg Finsupp.degree (Finset.mem_antidiagonal.mp h)
  by_cases hk : Finsupp.degree m = k
  · rw [if_pos hk]
    apply Finset.sum_congr rfl
    intro ab hab
    have hh := (deg hab).trans hk
    symm
    rw [Finset.sum_eq_single (Finsupp.degree ab.1)]
    · have hsub : Finsupp.degree ab.2 = k - Finsupp.degree ab.1 := by omega
      simp [coeff_homogeneousComponent, hsub]
    · intro i _ hi
      simp [coeff_homogeneousComponent, Ne.symm hi]
    · intro hn
      simp only [Finset.mem_range] at hn
      omega
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro ab hab
    have hh := deg hab
    apply Finset.sum_eq_zero
    intro i hi
    have hir := Finset.mem_range.mp hi
    by_cases ha : Finsupp.degree ab.1 = i
    · have hb : Finsupp.degree ab.2 ≠ k-i := by omega
      simp [coeff_homogeneousComponent, hb]
    · simp [coeff_homogeneousComponent, ha]

theorem trLayer_vanish (p : MvPolynomial V R) (i : ℕ) (hi : p.totalDegree < i) :
    homogeneousComponent i p = 0 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  by_cases h : p.coeff m = 0
  · simp [h]
  · have hs : m ∈ p.support := mem_support_iff.mpr h
    have hl : Finsupp.degree m ≤ p.totalDegree := le_totalDegree hs
    have hn : Finsupp.degree m ≠ i := by omega
    simp [hn]

theorem trLayer_sum (p : MvPolynomial V R) (d : ℕ) (hd : p.totalDegree ≤ d) :
    (∑ i ∈ Finset.range (d+1), homogeneousComponent i p) = p := by
  classical
  calc
    _ = ∑ i ∈ Finset.range (p.totalDegree+1), homogeneousComponent i p := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))
      intro i _ hi
      exact trLayer_vanish p i (by simp only [Finset.mem_range] at hi; omega)
    _ = p := sum_homogeneousComponent p

end TrLayer
```
