```lean
open MvPolynomial

private theorem qt_zero_solution {ι R : Type} [Fintype ι] [CommRing R]
    [IsDomain R] [CharZero R] (g : ι → Polynomial R)
    (a : ι → ι → Polynomial R) (h0 : ∀ i, (g i).coeff 0 = 0)
    (hd : ∀ i, Polynomial.derivative (g i) = ∑ j, g j * a i j) :
    ∀ i, g i = 0 := by
  classical
  have hc : ∀ k i, (g i).coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact h0
      | succ k =>
        intro i
        have hm (j : ι) : (g j * a i j).coeff k = 0 := by
          rw [Polynomial.coeff_mul]
          apply Finset.sum_eq_zero
          rintro ⟨r, s⟩ hrs
          have he : r + s = k := by
            first
            | simpa using hrs
            | exact Finset.HasAntidiagonal.mem_antidiagonal.mp hrs
            | exact Finset.Nat.mem_antidiagonal.mp hrs
            | exact?
          rw [ih r (by omega) j, zero_mul]
        have hsum (S : Finset ι) : (∑ j ∈ S, g j * a i j).coeff k = 0 := by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert j S hj ihS =>
            rw [Finset.sum_insert hj, Polynomial.coeff_add, hm j, ihS, add_zero]
        have hh : (Polynomial.derivative (g i)).coeff k = 0 :=
          (congrArg (fun f : Polynomial R => f.coeff k) (hd i)).trans (hsum Finset.univ)
        have hn : (↑k + 1 : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        simpa [Polynomial.coeff_derivative, mul_eq_zero, hn] using hh
  intro i
  ext k
  simpa using hc k i

theorem slices_conjugate_of_zero_acceleration {ι : Type} [Fintype ι]
    (v : ι → MvPolynomial ι ℂ)
    (hv : ∀ i, (∑ j, v j * pderiv j (v i)) = 0)
    (p q : MvPolynomial ι ℂ)
    (hp : (∑ j, v j * pderiv j p) = 1)
    (hq : (∑ j, v j * pderiv j q) = 1) :
    ∃ E : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ, E p = q := by
  classical
  let R := MvPolynomial ι ℂ
  let F : R →ₐ[ℂ] Polynomial R :=
    aeval fun i => Polynomial.C (X i) + Polynomial.C (v i) * Polynomial.X
  have FX (i : ι) : F (X i) = Polynomial.C (X i) + Polynomial.C (v i) * Polynomial.X :=
    aeval_X _ _
  have FC (z : ℂ) : F (C z) = Polynomial.C (C z) := F.commutes z
  have chain (f : R) :
      Polynomial.derivative (F f) = ∑ j, Polynomial.C (v j) * F (pderiv j f) := by
    calc
      _ = ∑ j, Polynomial.derivative (F (X j)) * F (pderiv j f) :=
        qc_chain F (fun r => Polynomial.derivative (F r))
          (by intro c; simp [FC]) (by intro r s; simp)
          (by intro r s; simp [Polynomial.derivative_mul, mul_comm, add_comm]) f
      _ = _ := by simp [FX, Polynomial.derivative_mul]
  have ccC (r : R) : qc_cc R (Polynomial.C r) = r := Polynomial.coeff_C_zero
  have ccX : qc_cc R Polynomial.X = 0 := Polynomial.coeff_X_zero
  have hzero : (qc_cc R).comp F = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change qc_cc R (F (X i)) = X i
    rw [FX, map_add, map_mul, ccX, mul_zero, add_zero, ccC]
  have cf (r : R) : (F r).coeff 0 = r := DFunLike.congr_fun hzero r

  let g (i : ι) := F (v i) - Polynomial.C (v i)
  have hg (i : ι) : Polynomial.derivative (g i) =
      ∑ j, g j * (-F (pderiv j (v i))) := by
    calc
      _ = ∑ j, Polynomial.C (v j) * F (pderiv j (v i)) := by
        simp only [g, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, chain]
      _ = (∑ j, Polynomial.C (v j) * F (pderiv j (v i))) -
          F (∑ j, v j * pderiv j (v i)) := by rw [hv, map_zero, sub_zero]
      _ = _ := by
        rw [map_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul]
        dsimp only [g]
        ring
  have hgz := qt_zero_solution g (fun i j => -F (pderiv j (v i)))
    (by intro i; simp [g, cf]) hg
  have hFv (i : ι) : F (v i) = Polynomial.C (v i) := sub_eq_zero.mp (hgz i)

  have line (r : R) (hr : (∑ j, v j * pderiv j r) = 1) :
      F r = Polynomial.C r + Polynomial.X := by
    have h₁ : Polynomial.derivative (F r) = 1 := by
      rw [chain]
      simpa only [map_sum, map_mul, hFv, map_one] using congrArg F hr
    have h₂ : Polynomial.derivative (F r - Polynomial.X) = 0 := by
      simp [Polynomial.derivative_sub, h₁]
    have he := Polynomial.eq_C_of_derivative_eq_zero h₂
    have hc : (F r - Polynomial.X).coeff 0 = r := by
      rw [Polynomial.coeff_sub, cf, Polynomial.coeff_X_zero, sub_zero]
    rw [hc] at he
    linear_combination he
  let S (t : R) : Polynomial R →ₐ[ℂ] R :=
    Polynomial.eval₂AlgHom (AlgHom.id ℂ R) t (fun _ => Commute.all _ _)
  have SC (t r : R) : S t (Polynomial.C r) = r := by
    simp [S, Polynomial.eval₂AlgHom_apply]
  have SX (t : R) : S t Polynomial.X = t := by simp [S, Polynomial.eval₂AlgHom_apply]
  let U (t : R) := (S t).comp F
  have UX (t : R) (i : ι) : U t (X i) = X i + v i * t := by
    change S t (F (X i)) = _
    rw [FX, map_add, map_mul, SC, SC, SX]
  have Uv (t : R) (i : ι) : U t (v i) = v i := by
    change S t (F (v i)) = _
    rw [hFv, SC]
  have Ur (t r : R) (hr : (∑ j, v j * pderiv j r) = 1) : U t r = r + t := by
    change S t (F r) = _
    rw [line r hr, map_add, SC, SX]
  have Udiff (t : R) : U t (q - p) = q - p := by
    rw [map_sub, Ur t q hq, Ur t p hp]
    abel
  have inv (s t : R) (hst : s + t = 0) (ht : U s t = t) :
      (U s).comp (U t) = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change U s (U t (X i)) = X i
    rw [UX, map_add, map_mul, UX, Uv, ht]
    linear_combination (v i) * hst
  refine ⟨AlgEquiv.ofAlgHom (U (q - p)) (U (-(q - p)))
    (inv _ _ (by simp) (by rw [map_neg, Udiff]))
    (inv _ _ (by simp) (Udiff _)), ?_⟩
  change U (q - p) p = q
  rw [Ur _ _ hp]
  abel

theorem cancellation_of_quadratic_comparison_slice
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (hv : ∀ i, (∑ j, v j * pderiv j (v i)) = 0)
    (hs : (∑ j, v j * pderiv j (e Polynomial.X)) = 1)
    (q : MvPolynomial (Fin (n + 1)) ℂ)
    (hq : (∑ j, v j * pderiv j q) = 1) (hdeg : q.totalDegree ≤ 2) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  obtain ⟨E, hE⟩ := slices_conjugate_of_zero_acceleration v hv _ q hs hq
  apply cancellation_of_quadratic_slice n A (e.trans E)
  change (E (e Polynomial.X)).totalDegree ≤ 2
  rwa [hE]
```
