```lean
open MvPolynomial

theorem lf_eval_one_expansion {ι : Type*} (w : ι → ℕ)
    (s : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial (MvPolynomial ι ℂ))
    (hs : ∀ i, s (X i) = Polynomial.C (X i) * Polynomial.X ^ w i)
    (p : MvPolynomial ι ℂ) :
    p = ∑ k ∈ (s p).support, (s p).coeff k := by
  classical
  let v := (Polynomial.aeval (1 : MvPolynomial ι ℂ)).restrictScalars ℂ
  have hC (a : MvPolynomial ι ℂ) : v (Polynomial.C a) = a :=
    (Polynomial.aeval (1 : MvPolynomial ι ℂ)).commutes a
  have hX : v Polynomial.X = 1 := Polynomial.aeval_X _
  have hid : v.comp s = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change v (s (X i)) = X i
    rw [hs, map_mul, map_pow, hC, hX, one_pow, mul_one]
  have e : v (s p) = p := DFunLike.congr_fun hid p
  rw [← e] at ⊢ₗ
  change (s p).eval 1 = _
  first
  | simp [Polynomial.eval_eq_sum, Polynomial.sum]
  | simp [Polynomial.eval, Polynomial.eval₂, Polynomial.sum]

theorem lf_product_at_bound {A : Type*} [CommRing A] [IsDomain A]
    (p q : Polynomial A) (a b : ℕ) (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  by_cases pz : p = 0
  · simp [pz]
  by_cases qz : q = 0
  · simp [qz]
  by_cases pa : p.natDegree = a
  · by_cases qb : q.natDegree = b
    · subst a
      subst b
      rw [← Polynomial.natDegree_mul pz qz]
      exact Polynomial.leadingCoeff_mul
    · have hlt : (p * q).natDegree < a + b := by
        rw [Polynomial.natDegree_mul pz qz]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        Polynomial.coeff_eq_zero_of_natDegree_lt (show q.natDegree < b by omega), mul_zero]
  · have hlt : (p * q).natDegree < a + b := by
      rw [Polynomial.natDegree_mul pz qz]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < a by omega), zero_mul]

theorem lf_filtered_piece {ι A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (w : ι → ℕ)
    (s : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial (MvPolynomial ι ℂ))
    (hs : ∀ i, s (X i) = Polynomial.C (X i) * Polynomial.X ^ w i)
    (f : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial A) (τ : MvPolynomial ι ℂ →ₐ[ℂ] A)
    (hf : ∀ i, (f (X i)).natDegree ≤ w i)
    (ht : ∀ i, (f (X i)).coeff (w i) = τ (X i))
    (p : MvPolynomial ι ℂ) (k : ℕ) :
    (f ((s p).coeff k)).natDegree ≤ k ∧
      (f ((s p).coeff k)).coeff k = τ ((s p).coeff k) := by
  classical
  have sc (a : ℂ) : s (C a) = Polynomial.C (C a) := s.commutes a
  have fc (a : ℂ) : f (C a) = Polynomial.C (algebraMap ℂ A a) := f.commutes a
  have tc (a : ℂ) : τ (C a) = algebraMap ℂ A a := τ.commutes a
  have cf (t : Polynomial (MvPolynomial ι ℂ)) (x : MvPolynomial ι ℂ) (d j : ℕ) :
      (t * (Polynomial.C x * Polynomial.X ^ d)).coeff j =
        if d ≤ j then t.coeff (j - d) * x else 0 := by
    simp only [← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
  induction p using MvPolynomial.induction_on generalizing k with
  | C a =>
    by_cases h : k = 0
    · subst k
      simp [sc, fc, tc]
    · simp [sc, Polynomial.coeff_C, h, Ne.symm h]
  | add p q hp hq =>
    obtain ⟨ap, bp⟩ := hp k
    obtain ⟨aq, bq⟩ := hq k
    simp only [map_add, Polynomial.coeff_add]
    exact ⟨Polynomial.natDegree_add_le.trans (max_le ap aq), by rw [bp, bq]⟩
  | mul_X p i hp =>
    by_cases hi : w i ≤ k
    · obtain ⟨ap, bp⟩ := hp (k - w i)
      simp only [map_mul, hs, cf, if_pos hi]
      have he := lf_product_at_bound (f ((s p).coeff (k - w i))) (f (X i))
        (k - w i) (w i) ap (hf i)
      rw [Nat.sub_add_cancel hi, bp, ht] at he
      exact ⟨Polynomial.natDegree_mul_le.trans (by have := hf i; omega), he⟩
    · simp [hs, cf, hi]

theorem lf_filtered_top {ι A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (w : ι → ℕ)
    (s : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial (MvPolynomial ι ℂ))
    (hs : ∀ i, s (X i) = Polynomial.C (X i) * Polynomial.X ^ w i)
    (f : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial A) (τ : MvPolynomial ι ℂ →ₐ[ℂ] A)
    (hf : ∀ i, (f (X i)).natDegree ≤ w i)
    (ht : ∀ i, (f (X i)).coeff (w i) = τ (X i))
    (p : MvPolynomial ι ℂ) :
    (f p).coeff (s p).natDegree = τ (s p).leadingCoeff := by
  classical
  let D := (s p).natDegree
  have hw := lf_filtered_piece w s hs f τ hf ht p
  have expand := congrArg f (lf_eval_one_expansion w s hs p)
  rw [map_sum] at expand
  change (f p).coeff D = τ ((s p).coeff D)
  calc
    _ = ∑ k ∈ (s p).support, (f ((s p).coeff k)).coeff D := by
      rw [expand]
      simp
    _ = (f ((s p).coeff D)).coeff D := by
      apply Finset.sum_eq_single D
      · intro k hk hne
        have hle : k ≤ D :=
          Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hw k).1 (lt_of_le_of_ne hle hne))
      · intro h
        have hz : (s p).coeff D = 0 := by
          by_contra hn
          exact h (Polynomial.mem_support_iff.mpr hn)
        simp [hz]
    _ = _ := (hw D).2
```
