```lean
open MvPolynomial

theorem lf_eval_one_expansion {ι : Type*} (w : ι → ℕ)
    (s : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial (MvPolynomial ι ℂ))
    (hs : ∀ i, s (X i) = Polynomial.C (X i) * Polynomial.X ^ w i)
    (p : MvPolynomial ι ℂ) :
    p = ∑ k ∈ (s p).support, (s p).coeff k := by
  classical
  let R := MvPolynomial ι ℂ
  let v : Polynomial R →ₐ[ℂ] R :=
    (Polynomial.aeval (1 : R) : Polynomial R →ₐ[R] R).restrictScalars ℂ
  have hC (a : R) : v (Polynomial.C a) = a :=
    (Polynomial.aeval (1 : R) : Polynomial R →ₐ[R] R).commutes a
  have hX : v Polynomial.X = 1 := Polynomial.aeval_X _
  have hid : v.comp s = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change v (s (X i)) = X i
    rw [hs, map_mul, map_pow, hC, hX, one_pow, mul_one]
  have e : v (s p) = p := DFunLike.congr_fun hid p
  calc
    p = (s p).eval 1 := e.symm
    _ = _ := by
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
      change (p * q).leadingCoeff = p.leadingCoeff * q.leadingCoeff
      rw [Polynomial.leadingCoeff_mul]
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
    · simp [sc, Polynomial.coeff_C, h]
  | add p q hp hq =>
    obtain ⟨ap, bp⟩ := hp k
    obtain ⟨aq, bq⟩ := hq k
    simp only [map_add, Polynomial.coeff_add]
    exact ⟨le_trans (Polynomial.natDegree_add_le _ _) (max_le ap aq), by rw [bp, bq]⟩
  | mul_X p i hp =>
    by_cases hi : w i ≤ k
    · obtain ⟨ap, bp⟩ := hp (k - w i)
      simp only [map_mul, hs, cf, if_pos hi]
      have he := lf_product_at_bound (f ((s p).coeff (k - w i))) (f (X i))
        (k - w i) (w i) ap (hf i)
      rw [Nat.sub_add_cancel hi, bp, ht] at he
      exact ⟨le_trans Polynomial.natDegree_mul_le
        (show (f ((s p).coeff (k - w i))).natDegree + (f (X i)).natDegree ≤ k by
          have := hf i
          omega), he⟩
    · simp [hs, cf, hi]

theorem lf_filtered_top_bound {ι A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (w : ι → ℕ)
    (s : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial (MvPolynomial ι ℂ))
    (hs : ∀ i, s (X i) = Polynomial.C (X i) * Polynomial.X ^ w i)
    (f : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial A) (τ : MvPolynomial ι ℂ →ₐ[ℂ] A)
    (hf : ∀ i, (f (X i)).natDegree ≤ w i)
    (ht : ∀ i, (f (X i)).coeff (w i) = τ (X i))
    (p : MvPolynomial ι ℂ) :
    (f p).natDegree ≤ (s p).natDegree ∧
      (f p).coeff (s p).natDegree = τ (s p).leadingCoeff := by
  classical
  let D := (s p).natDegree
  have hw := lf_filtered_piece w s hs f τ hf ht p
  have expand := congrArg f (lf_eval_one_expansion w s hs p)
  rw [map_sum] at expand
  have indexBound (k) (hk : k ∈ (s p).support) : k ≤ D :=
    Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)
  constructor
  · have H (t : Finset ℕ) (hl : ∀ k ∈ t, k ≤ D) :
        (∑ k ∈ t, f ((s p).coeff k)).natDegree ≤ D := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert k t hn ih =>
        rw [Finset.sum_insert hn]
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (max_le ((hw k).1.trans (hl k (Finset.mem_insert_self _ _)))
            (ih (fun l h => hl l (Finset.mem_insert_of_mem h))))
    rw [expand]
    exact H _ indexBound
  · change (f p).coeff D = τ ((s p).coeff D)
    calc
      _ = ∑ k ∈ (s p).support, (f ((s p).coeff k)).coeff D := by
        rw [expand]
        simp
      _ = (f ((s p).coeff D)).coeff D := by
        apply Finset.sum_eq_single D
        · intro k hk hne
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (hw k).1 (lt_of_le_of_ne (indexBound k hk) hne))
        · intro h
          have hz : (s p).coeff D = 0 := by
            by_contra hn
            exact h (Polynomial.mem_support_iff.mpr hn)
          simp [hz]
      _ = _ := (hw D).2

theorem lf_coordinate_of_filtered_section {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (ρ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (hker : RingHom.ker ρ = Ideal.span {F})
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ a, ρ (b a) = a)
    (δ : MvPolynomial (Fin (m + 1)) ℂ → ℕ)
    (hred : ∀ r, δ (r - b (ρ r)) ≤ δ r)
    (hgrow : ∀ q, q ≠ 0 → δ q < δ (F * q)) :
    IsCoordinate (m + 1) F := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  let S := E.range
  have hc (a) : b a ∈ S := ⟨Polynomial.C a, by simp [E, Polynomial.eval₂AlgHom_apply]⟩
  have hF : F ∈ S := ⟨Polynomial.X, by simp [E, Polynomial.eval₂AlgHom_apply]⟩
  have allmem : ∀ d : ℕ, ∀ r, δ r = d → r ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hd
      have hm : r - b (ρ r) ∈ RingHom.ker ρ := by
        change ρ (r - b (ρ r)) = 0
        rw [map_sub, hsec, sub_self]
      rw [hker] at hm
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hm
      by_cases hz : q = 0
      · rw [hz, mul_zero, sub_eq_zero] at hq
        exact hq.symm ▸ hc (ρ r)
      have hlt : δ q < d := calc
        δ q < δ (F * q) := hgrow _ hz
        _ = δ (r - b (ρ r)) := congrArg δ hq.symm
        _ ≤ δ r := hred r
        _ = d := hd
      have he : b (ρ r) + F * q = r := by rw [← hq]; abel
      have hm' := S.add_mem (hc (ρ r)) (S.mul_mem hF (ih _ hlt q rfl))
      rwa [he] at hm'
  apply Problem.isCoordinate_of_single_chart F b []
  · simp
  · intro i
    simpa only [List.map_nil, List.prod_nil, one_mul] using allmem _ (X i) rfl
```
