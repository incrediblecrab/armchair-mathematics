```lean
open scoped Polynomial
open MvPolynomial

def mateWeight (B : ℕ) (m : Fin 3 →₀ ℕ) : ℕ :=
  m 0 + (B + 2) * (m 1 + (B + 2) * m 2)

theorem mateWeight_injective_on_box (B : ℕ) {m n : Fin 3 →₀ ℕ}
    (hm : ∀ i, m i ≤ B) (hn : ∀ i, n i ≤ B)
    (he : mateWeight B m = mateWeight B n) : m = n := by
  have digits {i j s t : ℕ} (hi : i < B+2) (hj : j < B+2)
      (h : i + (B+2)*s = j + (B+2)*t) : i = j ∧ s = t := by
    have e := congrArg (· % (B+2)) h
    have hij : i = j := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using e
    subst j
    exact ⟨rfl, mul_left_cancel₀ (by omega : B+2 ≠ 0) (Nat.add_left_cancel h)⟩
  obtain ⟨h0, ht⟩ := digits (i := m 0) (j := n 0)
    (by have := hm 0; omega) (by have := hn 0; omega) he
  obtain ⟨h1, h2⟩ := digits (i := m 1) (j := n 1)
    (by have := hm 1; omega) (by have := hn 1; omega) ht
  apply Finsupp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem mate_distinct_degrees_sum {K ι : Type*} [Field K]
    (s : Finset ι) (v : ι → K[X]) (hs : s.Nonempty)
    (hn : ∀ i ∈ s, v i ≠ 0)
    (hi : ∀ i ∈ s, ∀ j ∈ s, (v i).natDegree = (v j).natDegree → i = j) :
    ∑ i ∈ s, v i ≠ 0 := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s (fun i => (v i).natDegree) hs
  intro hz
  have e := congrArg (fun p : K[X] => p.coeff (v a).natDegree) hz
  change (∑ i ∈ s, v i).coeff (v a).natDegree = (0 : K[X]).coeff _ at e
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single a, Polynomial.coeff_natDegree,
      Polynomial.coeff_zero] at e
  · exact (Polynomial.leadingCoeff_ne_zero.mpr (hn a ha)) e
  · intro j hj hja
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_ne (hmax j hj) (fun h => hja (hi j hj a ha h)))
  · intro h
    exact (h ha).elim

theorem mate_no_low_degree_relation {K : Type*} [Field K]
    (B D : ℕ) (hD : 0 < D) (ρ : MvPolynomial (Fin 3) K →ₐ[K] K[X])
    (hx : ∀ i, ρ (X i) ≠ 0)
    (d0 : (ρ (X 0)).natDegree = D)
    (d1 : (ρ (X 1)).natDegree = (B+2)*D)
    (d2 : (ρ (X 2)).natDegree = ((B+2)*(B+2))*D)
    (p : MvPolynomial (Fin 3) K) (hp : p ≠ 0)
    (hbox : ∀ m ∈ p.support, ∀ i, m i ≤ B) : ρ p ≠ 0 := by
  classical
  let v (m : Fin 3 →₀ ℕ) := ρ (monomial m (p.coeff m))
  have hc (c : K) : ρ (C c) = Polynomial.C c := ρ.commutes c
  have term (m : Fin 3 →₀ ℕ) :
      v m = Polynomial.C (p.coeff m) * ρ (X 0)^m 0 * ρ (X 1)^m 1 * ρ (X 2)^m 2 := by
    have mono : monomial m (p.coeff m) = C (p.coeff m) *
        ∏ i : Fin 3, (X i : MvPolynomial (Fin 3) K) ^ m i := by
      first
      | rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
        simp
      | simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    change ρ (monomial m (p.coeff m)) = _
    rw [mono, map_mul, hc, map_prod, Fin.prod_univ_three]
    simp only [map_pow]
    ring
  have props (m : Fin 3 →₀ ℕ) (hm : m ∈ p.support) :
      v m ≠ 0 ∧ (v m).natDegree = mateWeight B m * D := by
    have hcoeff : p.coeff m ≠ 0 := by simpa using hm
    have hc' := Polynomial.C_ne_zero.mpr hcoeff
    have h0 := pow_ne_zero (m 0) (hx 0)
    have h1 := pow_ne_zero (m 1) (hx 1)
    have h2 := pow_ne_zero (m 2) (hx 2)
    rw [term]
    refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hc' h0) h1) h2, ?_⟩
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hc' h0) h1) h2,
      Polynomial.natDegree_mul (mul_ne_zero hc' h0) h1, Polynomial.natDegree_mul hc' h0,
      Polynomial.natDegree_C]
    simp only [Polynomial.natDegree_pow, d0, d1, d2, mateWeight]
    ring
  have hs : p.support.Nonempty := by
    by_contra! h
    apply hp
    simpa [h] using p.as_sum
  have he : ρ p = ∑ m ∈ p.support, v m := by
    simpa only [map_sum, v] using congrArg ρ p.as_sum
  rw [he]
  apply mate_distinct_degrees_sum _ _ hs (fun m hm => (props m hm).1)
  intro m hm n hn h
  rw [(props m hm).2, (props n hn).2] at h
  exact mateWeight_injective_on_box B (hbox m hm) (hbox n hn)
    (mul_right_cancel₀ (Nat.ne_of_gt hD) h)
```
