```lean
open MvPolynomial

private theorem face_scale_monomial {ι K : Type*} [CommSemiring K]
    (e : ι →₀ ℕ) (s : K) (m : ℕ) :
    monomial e s * (m : MvPolynomial ι K) = monomial e (s * (m : K)) := by
  have hm : (m : MvPolynomial ι K) = monomial 0 (m : K) :=
    (map_natCast (C (σ := ι) (R := K)) m).symm
  rw [hm, MvPolynomial.monomial_mul, add_zero]

theorem face_binomial_expand {ι K : Type*} [CommSemiring K]
    (a b : ι →₀ ℕ) (s t : K) (k : ℕ) :
    (monomial a s + monomial b t)^k =
      ∑ i ∈ Finset.range (k+1), monomial (i • a + (k-i) • b)
        (s^i * t^(k-i) * (k.choose i : K)) := by
  rw [add_pow]
  simp only [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul, face_scale_monomial]

theorem face_trinomial_expand {ι K : Type*} [CommSemiring K]
    (a b c : ι →₀ ℕ) (s t u : K) (k : ℕ) :
    (monomial a s + monomial b t + monomial c u)^k =
      ∑ j ∈ Finset.range (k+1), ∑ i ∈ Finset.range (j+1),
        monomial (i • a + (j-i) • b + (k-j) • c)
          (s^i * t^(j-i) * (j.choose i : K) * u^(k-j) * (k.choose j : K)) := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [face_binomial_expand, Finset.sum_mul, Finset.sum_mul]
  simp only [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul, face_scale_monomial]

theorem face_binomial_coeff_unique {ι K : Type*} [CommSemiring K]
    (a b : ι →₀ ℕ) (s t : K) (k n : ℕ) (d : ι →₀ ℕ)
    (hn : n ≤ k) (hd : n • a + (k-n) • b = d)
    (hu : ∀ i ≤ k, i • a + (k-i) • b = d → i = n) :
    ((monomial a s + monomial b t)^k).coeff d =
      s^n * t^(k-n) * (k.choose n : K) := by
  classical
  rw [face_binomial_expand, MvPolynomial.coeff_sum, Finset.sum_eq_single n]
  · simp [MvPolynomial.coeff_monomial, hd]
  · intro i hi hin
    have hne : i • a + (k-i) • b ≠ d := fun h =>
      hin (hu i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h)
    simp [MvPolynomial.coeff_monomial, hne]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim

theorem face_trinomial_coeff_unique {ι K : Type*} [CommSemiring K]
    (a b c : ι →₀ ℕ) (s t u : K) (k n m : ℕ) (d : ι →₀ ℕ)
    (hn : n ≤ m) (hm : m ≤ k) (hd : n • a + (m-n) • b + (k-m) • c = d)
    (hu : ∀ j ≤ k, ∀ i ≤ j, i • a + (j-i) • b + (k-j) • c = d → i = n ∧ j = m) :
    ((monomial a s + monomial b t + monomial c u)^k).coeff d =
      s^n * t^(m-n) * (m.choose n : K) * u^(k-m) * (k.choose m : K) := by
  classical
  rw [face_trinomial_expand, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single n]
    · simp [MvPolynomial.coeff_monomial, hd]
    · intro i hi hin
      have hne : i • a + (m-i) • b + (k-m) • c ≠ d := fun h =>
        hin (hu m hm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h).1
      simp [MvPolynomial.coeff_monomial, hne]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim
  · intro j hj hjm
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i • a + (j-i) • b + (k-j) • c ≠ d := fun h =>
      hjm (hu j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h).2
    simp [MvPolynomial.coeff_monomial, hne]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim

theorem face_choose_ne_zero {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {n k : ℕ} (hn : n < p) (hk : k ≤ n) : (n.choose k : K) ≠ 0 := by
  have fac (a : ℕ) (ha : a < p) : (a.factorial : K) ≠ 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hcast : ((a+1 : ℕ) : K) ≠ 0 := by
        intro hz
        exact (not_le_of_gt ha) (Nat.le_of_dvd (Nat.succ_pos a)
          ((CharP.cast_eq_zero_iff K p _).mp hz))
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero hcast (ih (by omega))
  have h := congrArg (fun a : ℕ => (a : K)) (Nat.choose_mul_factorial_mul_factorial hk)
  simp only [Nat.cast_mul] at h
  intro hz
  rw [hz, zero_mul, zero_mul] at h
  exact fac n hn h.symm

theorem face_map_pderiv {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (i : ι) (A : MvPolynomial ι R) :
    MvPolynomial.map f (pderiv i A) = pderiv i (MvPolynomial.map f A) := by
  ext d
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv, map_mul, map_add,
    map_natCast, map_one]

theorem face_specialized_power_divergence {ι R K : Type*} [Fintype ι]
    [CommRing R] [Field K] (l : ℕ) [CharP K (l+2)] (f : R →+* K)
    (F H : MvPolynomial ι R) (G : ι → MvPolynomial ι R)
    (he : H * F = ∑ i, (F * pderiv i (G i) - G i * pderiv i F)) :
    ∃ B : ι → MvPolynomial ι K,
      MvPolynomial.map f H * (MvPolynomial.map f F)^(l+1) = ∑ i, pderiv i (B i) := by
  let T := MvPolynomial.map f F
  let U := MvPolynomial.map f H
  let A (i : ι) := MvPolynomial.map f (G i)
  have he' := congrArg (MvPolynomial.map f) he
  simp only [map_mul, map_sum, map_sub, face_map_pderiv] at he'
  change U * T = ∑ i, (T * pderiv i (A i) - A i * pderiv i T) at he'
  have hn : ((l+1 : ℕ) : MvPolynomial ι K) = -1 := by
    have e := CharP.cast_eq_zero (MvPolynomial ι K) (l+2)
    rw [show l+2 = (l+1)+1 by omega, Nat.cast_add, Nat.cast_one] at e
    linear_combination e
  have hp (i : ι) (j : ℕ) : pderiv i (T^(j+1)) =
      ((j+1 : ℕ) : MvPolynomial ι K) * T^j * pderiv i T := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ T (j+1), Derivation.leibniz, ih]
      simp only [smul_eq_mul, Nat.cast_succ, pow_succ]
      ring
  refine ⟨fun i => A i * T^(l+1), ?_⟩
  change U * T^(l+1) = _
  calc
    _ = (U*T)*T^l := by rw [pow_succ']; ring
    _ = _ := by
      rw [he', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Derivation.leibniz, hp i l, hn]
      simp only [smul_eq_mul, pow_succ]
      ring
```
