```lean
theorem slice_inverse_lifts_through_coefficient_powers
    {R : Type*} [CommRing R] (a b : R) (N : ℕ) (hab : a ∣ b ^ N)
    (f g : Polynomial R)
    (hfg : Polynomial.C b ∣ Polynomial.X - Polynomial.aeval g f)
    (hgf : Polynomial.C b ∣ Polynomial.X - Polynomial.aeval f g) :
    ∃ h : Polynomial R,
      Polynomial.C a ∣ Polynomial.X - Polynomial.aeval h f ∧
      Polynomial.C a ∣ Polynomial.X - Polynomial.aeval f h := by
  let B : Polynomial R := Polynomial.C b
  let E (t : Polynomial R) : Polynomial R →ₐ[R] Polynomial R := Polynomial.aeval t
  have EX (t : Polynomial R) : E t Polynomial.X = t := by
    apply Polynomial.aeval_X
  have EC (t : Polynomial R) (r : R) : E t (Polynomial.C r) = Polynomial.C r :=
    (E t).commutes r
  have EB (t : Polynomial R) : E t B = B := EC t b
  have agree (F G : Polynomial R →ₐ[R] Polynomial R)
      (h : F Polynomial.X = G Polynomial.X) : F = G := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro r
      exact (F.commutes r).trans (G.commutes r).symm
    · exact h
  have Eid (p : Polynomial R) : E Polynomial.X p = p := by
    have he : E Polynomial.X = AlgHom.id R (Polynomial R) :=
      agree _ _ (EX Polynomial.X)
    exact DFunLike.congr_fun he p
  have comp (u v p : Polynomial R) : E u (E v p) = E (E u v) p := by
    have he : (E u).comp (E v) = E (E u v) := by
      apply agree
      change E u (E v Polynomial.X) = E (E u v) Polynomial.X
      simp only [EX]
    exact DFunLike.congr_fun he p
  have diff (u v p : Polynomial R) : u - v ∣ E u p - E v p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | monomial n r =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, EC, EX, ← mul_sub]
      apply dvd_mul_of_dvd_right
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨k, hk⟩ := ih
        refine ⟨k * u + v ^ n, ?_⟩
        simp only [pow_succ]
        linear_combination u * hk
  have close {d t : Polynomial R} (ht : d ∣ Polynomial.X - t) (p : Polynomial R) :
      d ∣ p - E t p := by
    simpa only [Eid] using dvd_trans ht (diff Polynomial.X t p)
  have liftPreimage (n : ℕ) (p : Polynomial R) :
      ∃ q : Polynomial R, B ^ n ∣ p - E f q := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨q, k, hk⟩ := ih
      have hstep : B ∣ k - E f (E g k) := by
        rw [comp]
        exact close (t := E f g) hgf k
      obtain ⟨l, hl⟩ := hstep
      refine ⟨q + B ^ n * E g k, l, ?_⟩
      rw [map_add, map_mul, map_pow, EB, pow_succ]
      linear_combination hk + B ^ n * hl
  have reflectPower (t : Polynomial R) (ht : B ∣ Polynomial.X - t) (n : ℕ) :
      ∀ p : Polynomial R, B ^ n ∣ E t p → B ^ n ∣ p := by
    induction n with
    | zero => intro p _; simp
    | succ n ih =>
      intro p hp
      have hpow : B ^ n ∣ B ^ (n + 1) := ⟨B, pow_succ B n⟩
      obtain ⟨k, hk⟩ := ih p (dvd_trans hpow hp)
      obtain ⟨l, hl⟩ := close ht k
      have hd : B ^ (n + 1) ∣ p - E t p := by
        refine ⟨l, ?_⟩
        rw [hk, map_mul, map_pow, EB, ← mul_sub, hl, pow_succ, mul_assoc]
      simpa only [sub_add_cancel] using dvd_add hd hp
  obtain ⟨h, hh⟩ := liftPreimage N Polynomial.X
  have hleft : B ^ N ∣ Polynomial.X - E h f := by
    apply reflectPower (E g f) hfg N
    have H : B ^ N ∣ E f (Polynomial.X - E h f) := by
      rw [map_sub, EX, comp]
      exact close hh f
    simpa only [map_pow, EB, comp] using map_dvd (E g) H
  have hd : Polynomial.C a ∣ B ^ N := by
    simpa only [B, map_pow] using map_dvd (Polynomial.C : R →+* Polynomial R) hab
  exact ⟨h, dvd_trans hd hleft, dvd_trans hd hh⟩
```
