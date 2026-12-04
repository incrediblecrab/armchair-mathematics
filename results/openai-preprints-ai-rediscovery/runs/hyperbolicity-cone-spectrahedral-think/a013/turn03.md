```lean
open scoped BigOperators
open Polynomial

private theorem marked_linear_factors_dvd_of_sum_sq {β : Type*} [Fintype β]
    (L : List ℝ) (F : β → Polynomial ℝ) (G : Polynomial ℝ)
    (h : ∑ i, (F i)^2 =
      (L.map (fun r => (X - C r : Polynomial ℝ))).prod ^ 2 * G) :
    ∀ i, (L.map (fun r => (X - C r : Polynomial ℝ))).prod ∣ F i := by
  classical
  induction L generalizing F with
  | nil => simp
  | cons r L ih =>
    let U : Polynomial ℝ := X - C r
    let B := (L.map (fun t => (X - C t : Polynomial ℝ))).prod
    change ∑ i, (F i)^2 = (U * B)^2 * G at h
    let ev := Polynomial.evalRingHom r
    have hu : ev U = 0 := by simp [ev, U]
    have hz : ∑ i, (ev (F i))^2 = 0 := by
      simpa only [map_sum, map_mul, map_pow, hu, zero_mul, zero_pow (by decide : 2 ≠ 0)]
        using congrArg ev h
    have hd (i : β) : U ∣ F i := by
      have hle : (ev (F i))^2 ≤ ∑ j : β, (ev (F j))^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (ev (F j))) (Finset.mem_univ i)
      rw [hz] at hle
      have he : ev (F i) = 0 := by nlinarith
      exact Polynomial.dvd_iff_isRoot.mpr he
    choose Q hQ using hd
    have hU : U ≠ 0 := Polynomial.X_sub_C_ne_zero r
    have hcancel : ∑ i, (Q i)^2 = B^2 * G := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hU)
      simpa only [hQ, mul_pow, ← Finset.mul_sum, mul_assoc] using h
    intro i
    change U * B ∣ F i
    obtain ⟨q, hq⟩ := ih Q hcancel i
    exact ⟨q, by rw [hQ i, hq]; exact (mul_assoc _ _ _).symm⟩

/-- A real-fibered monic multiplier cannot turn a non-SOS polynomial into
an SOS by multiplication by its square. Every summand is itself divisible
by the multiplier, even for repeated fiber roots. -/
theorem marked_real_fiber_sos_cancel {ι β : Type} [Fintype β]
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (D G : Polynomial (MvPolynomial ι ℝ)) (hD : D.Monic)
    (F : β → Polynomial (MvPolynomial ι ℝ))
    (hroots : ∀ x ∈ Set.univ.pi s, ∃ L : List ℝ,
      D.map (MvPolynomial.eval x) =
        (L.map (fun r => (X - C r : Polynomial ℝ))).prod)
    (h : ∑ i, (F i)^2 = D^2 * G) :
    ∃ Q : β → Polynomial (MvPolynomial ι ℝ),
      (∀ i, F i = D * Q i) ∧ G = ∑ i, (Q i)^2 := by
  classical
  have fiber (x : ι → ℝ) (hx : x ∈ Set.univ.pi s) (i : β) :
      D.map (MvPolynomial.eval x) ∣ (F i).map (MvPolynomial.eval x) := by
    obtain ⟨L, hL⟩ := hroots x hx
    let E := Polynomial.mapRingHom (MvPolynomial.eval x)
    have he : ∑ j, (E (F j))^2 = (E D)^2 * E G := by
      simpa only [map_sum, map_pow, map_mul] using congrArg E h
    change ∑ j, ((F j).map (MvPolynomial.eval x))^2 =
      (D.map (MvPolynomial.eval x))^2 * G.map (MvPolynomial.eval x) at he
    rw [hL] at he ⊢
    exact marked_linear_factors_dvd_of_sum_sq L _ _ he i
  have hd (i : β) : D ∣ F i := by
    apply (Polynomial.modByMonic_eq_zero_iff_dvd hD).mp
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    apply MvPolynomial.funext_set s hs
    intro x hx
    let f := MvPolynomial.eval x
    have hm : ((F i) %ₘ D).map f = (F i).map f %ₘ D.map f := by
      first
      | apply Polynomial.map_modByMonic <;> assumption
      | symm; apply Polynomial.map_modByMonic <;> assumption
      | exact?
    have hz : ((F i) %ₘ D).map f = 0 :=
      hm.trans ((Polynomial.modByMonic_eq_zero_iff_dvd (hD.map f)).mpr (fiber x hx i))
    simpa [Polynomial.coeff_map, f] using
      congrArg (fun p : Polynomial ℝ => p.coeff k) hz
  choose Q hQ using hd
  refine ⟨Q, hQ, ?_⟩
  symm
  apply mul_left_cancel₀ (pow_ne_zero 2 hD.ne_zero)
  simpa only [hQ, mul_pow, ← Finset.mul_sum] using h
```
