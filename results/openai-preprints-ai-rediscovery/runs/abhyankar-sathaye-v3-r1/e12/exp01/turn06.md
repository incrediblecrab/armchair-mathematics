```lean
open scoped Polynomial
open MvPolynomial

theorem mate_C_ne_zero {A ι : Type*} [CommRing A] {d : A} (hd : d ≠ 0) :
    (C d : MvPolynomial ι A) ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : ι => (0 : A))) h
  exact hd (by simpa only [MvPolynomial.eval_C, map_zero] using he)

theorem mate_injective_of_nonzero_jac
    (θ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (hj : pderiv 0 (θ (X 0)) * pderiv 1 (θ (X 1)) -
      pderiv 1 (θ (X 0)) * pderiv 0 (θ (X 1)) ≠ 0) :
    Function.Injective θ := by
  classical
  let R := MvPolynomial (Fin 2) ℂ
  let w (m : Fin 2 →₀ ℕ) := m 0 + m 1
  have inc (m : Fin 2 →₀ ℕ) (i : Fin 2) :
      w (m + Finsupp.single i 1) = w m + 1 := by
    fin_cases i <;> simp [w, Finsupp.single_apply] <;> omega
  have closed (p : R) (hp : θ p = 0) (i : Fin 2) : θ (pderiv i p) = 0 := by
    have e₀ := Problem.repair_plane_chain (pderiv 0) θ p
    have e₁ := Problem.repair_plane_chain (pderiv 1) θ p
    rw [hp, map_zero] at e₀ e₁
    apply (mul_eq_zero.mp (b := pderiv 0 (θ (X 0)) * pderiv 1 (θ (X 1)) -
      pderiv 1 (θ (X 0)) * pderiv 0 (θ (X 1))) ?_).resolve_right hj
    fin_cases i
    · linear_combination -(pderiv 1 (θ (X 1))) * e₀ + (pderiv 0 (θ (X 1))) * e₁
    · linear_combination (pderiv 1 (θ (X 0))) * e₀ - (pderiv 0 (θ (X 0))) * e₁
  have aux (n : ℕ) : ∀ p : R, (∀ m, n ≤ w m → p.coeff m = 0) → θ p = 0 → p = 0 := by
    induction n with
    | zero =>
      intro p H _
      apply MvPolynomial.ext
      intro m
      simpa using H m (Nat.zero_le _)
    | succ n ih =>
      intro p H hp
      have hD (i : Fin 2) : pderiv i p = 0 := by
        apply ih _ ?_ (closed p hp i)
        intro m hm
        have h := H (m + Finsupp.single i 1) (by rw [inc]; omega)
        have h' : p.coeff (Finsupp.single i 1 + m) = 0 := by rwa [add_comm]
        simp [MvPolynomial.coeff_pderiv, h, h']
      have hC : p = C (p.coeff 0) := by
        apply MvPolynomial.ext
        intro m
        by_cases hm : m = 0
        · subst m
          simp
        obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra! h
          exact hm (Finsupp.ext fun j => h j)
        have hle : Finsupp.single i 1 ≤ m := by
          intro j
          by_cases h : i = j
          · subst j
            simpa using (show 1 ≤ m i by omega)
          · simp [Finsupp.single_apply, h, Ne.symm h]
        let e := m - Finsupp.single i 1
        have he : e + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
        have he' : Finsupp.single i 1 + e = m := by rwa [add_comm]
        have hcoeff := congrArg (fun q : R => q.coeff e) (hD i)
        change (pderiv i p).coeff e = (0 : R).coeff e at hcoeff
        have hz : p.coeff m * ((e i : ℂ) + 1) = 0 := by
          simpa [MvPolynomial.coeff_pderiv, he, he'] using hcoeff
        have hne : (e i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e i)
        simpa [MvPolynomial.coeff_C, hm, Ne.symm hm] using (mul_eq_zero.mp hz).resolve_right hne
      have hc : θ (C (p.coeff 0)) = C (p.coeff 0) := θ.commutes _
      exact hC.trans (hc.symm.trans ((congrArg θ hC.symm).trans hp))
  apply (injective_iff_map_eq_zero θ).2
  intro p hp
  apply aux (p.support.sup w + 1) p ?_ hp
  intro m hm
  by_contra hn
  have hmem : m ∈ p.support := by simpa using hn
  have hle : w m ≤ p.support.sup w := Finset.le_sup hmem
  omega
```
