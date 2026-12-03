```lean
open MvPolynomial

private theorem fa_irred_slice_fiber {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) (c : ℂ) :
    Irreducible (e Polynomial.X - C c) := by
  let ρ : A →+* MvPolynomial (Fin (n + 1)) ℂ := e.toAlgHom.toRingHom.comp Polynomial.C
  have hρ : Function.Injective ρ := e.injective.comp Polynomial.C_injective
  letI : IsDomain A := Function.Injective.isDomain ρ hρ
  have hc : e (Polynomial.C (algebraMap ℂ A c)) = C c := e.commutes c
  rw [← hc, ← map_sub]
  have h : Irreducible (Polynomial.X - Polynomial.C (algebraMap ℂ A c)) :=
    Polynomial.irreducible_X_sub_C _
  first
  | exact e.toMulEquiv.irreducible_iff.mpr h
  | exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr h
  | exact e.toMulEquiv.irreducible h
  | exact?

private theorem fa_unit_degree {σ : Type} {q : MvPolynomial σ ℂ} (hq : IsUnit q) :
    q.totalDegree = 0 := by
  obtain ⟨u, rfl⟩ := hq
  have hu : (↑u : MvPolynomial σ ℂ) ≠ 0 := u.ne_zero
  have hv : (↑(u⁻¹) : MvPolynomial σ ℂ) ≠ 0 := (u⁻¹).ne_zero
  have h : ((↑u : MvPolynomial σ ℂ) * ↑(u⁻¹)).totalDegree =
      (↑u : MvPolynomial σ ℂ).totalDegree + (↑(u⁻¹) : MvPolynomial σ ℂ).totalDegree := by
    first | exact totalDegree_mul_of_isDomain hu hv | exact?
  simp at h <;> omega

theorem slice_degree_le_one_of_constant_hyperplane {n : ℕ} {A : Type}
    [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (i : Fin (n + 1)) (k c : ℂ)
    (hd : X i - C k ∣ e Polynomial.X - C c) :
    (e Polynomial.X).totalDegree ≤ 1 := by
  have hn : ¬ IsUnit (X i - C k : MvPolynomial (Fin (n + 1)) ℂ) := by
    intro h
    have hh := h.map (eval (fun _ : Fin (n + 1) => k))
    simpa using hh
  obtain ⟨q, hq⟩ := hd
  have hu : IsUnit q := ((fa_irred_slice_fiber e c).isUnit_or_isUnit hq).resolve_left hn
  have hx : (X i - C k : MvPolynomial (Fin (n + 1)) ℂ).totalDegree ≤ 1 := by
    exact (totalDegree_sub _ _).trans (by simp)
  have he : e Polynomial.X = (X i - C k) * q + C c := by rw [← hq, sub_add_cancel]
  rw [he]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  simpa only [fa_unit_degree hu, Nat.add_zero] using
    (totalDegree_mul (X i - C k) q).trans (Nat.add_le_add_right hx q.totalDegree)

theorem slice_degree_le_one_of_common_coefficient_root {n : ℕ} {A : Type}
    [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (i : Fin (n + 1)) {ι : Type} [Fintype ι]
    (b : Polynomial ℂ) (a : ι → Polynomial ℂ) (q : ι → MvPolynomial (Fin (n + 1)) ℂ)
    (k : ℂ) (hk : ∀ j, (a j).eval k = 0)
    (hs : e Polynomial.X = Polynomial.aeval (X i) b +
      ∑ j, Polynomial.aeval (X i) (a j) * q j) :
    (e Polynomial.X).totalDegree ≤ 1 := by
  classical
  let T : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ := Polynomial.aeval (X i)
  have hdiv (p : Polynomial ℂ) : X i - C k ∣ T p - C (p.eval k) := by
    have hd : Polynomial.X - Polynomial.C k ∣ p - Polynomial.C (p.eval k) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
    have hTC (z : ℂ) : T (Polynomial.C z) = C z := T.commutes z
    have hTX : T Polynomial.X = X i := Polynomial.aeval_X _
    simpa only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_sub, hTC, hTX] using (map_dvd T.toRingHom hd)
  apply slice_degree_le_one_of_constant_hyperplane e i k (b.eval k)
  rw [hs, add_sub_right_comm]
  apply dvd_add (hdiv b)
  apply Finset.dvd_sum
  intro j _
  apply dvd_mul_of_dvd_left _ _
  simpa [hk j] using hdiv (a j)
```
