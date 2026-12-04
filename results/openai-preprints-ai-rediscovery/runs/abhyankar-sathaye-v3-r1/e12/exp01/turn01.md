```lean
open scoped Polynomial
open MvPolynomial

theorem mate_residue_derivative {R : Type*} [CommRing R] [Algebra ℂ R]
    (F : R) (ρ : R →ₐ[ℂ] ℂ[X]) (hker : ∀ r : R, ρ r = 0 ↔ F ∣ r)
    (D : Derivation ℂ R R) (hDF : D F = 0)
    (u : R) (hu : ρ u = Polynomial.X) (v : R) :
    ρ (D v) = (ρ v).derivative * ρ (D u) := by
  let E := Polynomial.aeval u
  have eX : E Polynomial.X = u := Polynomial.aeval_X _
  have eC (a : ℂ) : E (Polynomial.C a) = algebraMap ℂ R a := E.commutes a
  have re : ρ.comp E = AlgHom.id ℂ ℂ[X] := by
    apply Polynomial.algHom_ext
    change ρ (E Polynomial.X) = Polynomial.X
    rw [eX, hu]
  have re' (p : ℂ[X]) : ρ (E p) = p := DFunLike.congr_fun re p
  have chain (p : ℂ[X]) : D (E p) = E p.derivative * D u := by
    have powers (n : ℕ) : D (E (Polynomial.X ^ n)) =
        E ((Polynomial.X : ℂ[X]) ^ n).derivative * D u := by
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_X,
          map_mul, map_add, map_one, eX, Derivation.leibniz, smul_eq_mul, ih] <;> ring
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq] <;> ring
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        map_mul, eC, Derivation.leibniz, smul_eq_mul, powers]
      simp <;> ring
  obtain ⟨s, hs⟩ := (hker (v - E (ρ v))).mp (by rw [map_sub, re', sub_self])
  have hf : ρ F = 0 := (hker F).mpr dvd_rfl
  have he := congrArg (fun r : R => ρ (D r)) hs
  change ρ (D (v - E (ρ v))) = ρ (D (F * s)) at he
  simpa only [map_sub, chain, Derivation.leibniz, smul_eq_mul, hDF, map_mul, map_add,
    re', hf, map_zero, mul_zero, zero_mul, add_zero, sub_eq_zero] using he

theorem mate_kernel_of_nonzero_residue {ι : Type*} (F : MvPolynomial ι ℂ)
    (hdeg : 0 < F.totalDegree)
    (ρ : MvPolynomial ι ℂ →ₐ[ℂ] ℂ[X]) (hsur : Function.Surjective ρ)
    (hker : ∀ r, ρ r = 0 ↔ F ∣ r)
    (D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)) (hDF : D F = 0)
    (hnon : ∃ v, ρ (D v) ≠ 0) (G : MvPolynomial ι ℂ) (hG : D G = 0) :
    ∃ p : ℂ[X], Polynomial.aeval F p = G := by
  obtain ⟨u, hu⟩ := hsur Polynomial.X
  have der := mate_residue_derivative F ρ hker D hDF u hu
  obtain ⟨v, hv⟩ := hnon
  have hdu : ρ (D u) ≠ 0 := by
    intro hz
    exact hv (by rw [der v, hz, mul_zero])
  have scalar (r : MvPolynomial ι ℂ) (hr : D r = 0) :
      ∃ c : ℂ, F ∣ r - C c := by
    have he := der r
    rw [hr, map_zero] at he
    have hd : (ρ r).derivative = 0 := (mul_eq_zero.mp he.symm).resolve_right hdu
    have hc : ρ r = Polynomial.C ((ρ r).coeff 0) := by
      apply Polynomial.ext
      intro n
      cases n with
      | zero => simp
      | succ n =>
        have hh := congrArg (fun p : ℂ[X] => p.coeff n) hd
        have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simpa [Polynomial.coeff_derivative, hn, mul_eq_zero] using hh
    refine ⟨(ρ r).coeff 0, (hker _).mp ?_⟩
    rw [map_sub, show ρ (C ((ρ r).coeff 0)) = Polynomial.C ((ρ r).coeff 0) from
      ρ.commutes _, sub_eq_zero]
    exact hc
  have hf : F ≠ 0 := by intro hz; simp [hz] at hdeg
  suffices aux : ∀ d : ℕ, ∀ r : MvPolynomial ι ℂ, r.totalDegree = d → D r = 0 →
      ∃ p : ℂ[X], Polynomial.aeval F p = r from aux _ G rfl hG
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hd hr
    obtain ⟨c, s, hs⟩ := scalar r hr
    have ec : Polynomial.aeval F (Polynomial.C c) = C c := (Polynomial.aeval F).commutes c
    by_cases hz : s = 0
    · exact ⟨Polynomial.C c, ec.trans (sub_eq_zero.mp (hs.trans (by simp [hz]))).symm⟩
    have hlt := totalDegree_sub r (C c)
    rw [hs, totalDegree_mul_of_isDomain hf hz, totalDegree_C, Nat.max_zero, hd] at hlt
    have hds := congrArg D hs
    have dc : D (C c) = 0 := by simp
    simp only [map_sub, hr, dc, sub_self, Derivation.leibniz, smul_eq_mul, hDF,
      mul_zero, add_zero, zero_add] at hds
    obtain ⟨p, hp⟩ := ih s.totalDegree (by omega) s rfl
      ((mul_eq_zero.mp hds.symm).resolve_left hf)
    refine ⟨Polynomial.C c + Polynomial.X * p, ?_⟩
    rw [map_add, map_mul, ec, Polynomial.aeval_X, hp, ← hs]
    abel
```
