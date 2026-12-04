```lean
open MvPolynomial

noncomputable def lfScale {ι : Type*} (w : ι → ℕ) :
    MvPolynomial ι ℂ →ₐ[ℂ] Polynomial (MvPolynomial ι ℂ) :=
  MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ w i)

theorem lfScale_X {ι : Type*} (w : ι → ℕ) (i : ι) :
    lfScale w (MvPolynomial.X i) =
      Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ w i :=
  MvPolynomial.aeval_X _ _

noncomputable def lfDegree {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℂ) : ℕ :=
  (lfScale w p).natDegree

noncomputable def lfInitial {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ :=
  (lfScale w p).leadingCoeff

theorem lfScale_piece {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℂ) (k : ℕ) :
    lfScale w ((lfScale w p).coeff k) =
      Polynomial.C ((lfScale w p).coeff k) * Polynomial.X ^ k := by
  classical
  have sc (a : ℂ) : lfScale w (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := (lfScale w).commutes a
  have cf (t : Polynomial (MvPolynomial ι ℂ)) (x : MvPolynomial ι ℂ) (d j : ℕ) :
      (t * (Polynomial.C x * Polynomial.X ^ d)).coeff j =
        if d ≤ j then t.coeff (j - d) * x else 0 := by
    simp only [← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
  induction p using MvPolynomial.induction_on generalizing k with
  | C a =>
    by_cases h : k = 0
    · subst k
      simp [sc]
    · simp [sc, Polynomial.coeff_C, h, Ne.symm h]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, add_mul]
  | mul_X p i hp =>
    by_cases h : w i ≤ k
    · simp only [map_mul, lfScale_X, cf, if_pos h, hp]
      have e : (Polynomial.X : Polynomial (MvPolynomial ι ℂ)) ^ k =
          Polynomial.X ^ (k - w i) * Polynomial.X ^ w i := by
        rw [← pow_add, Nat.sub_add_cancel h]
      rw [e]
      ring
    · simp only [map_mul, lfScale_X, cf, if_neg h, map_zero, zero_mul]

theorem lfScale_initial {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℂ) :
    lfScale w (lfInitial w p) =
      Polynomial.C (lfInitial w p) * Polynomial.X ^ lfDegree w p :=
  lfScale_piece w p _

theorem lf_lower_of_initial_dvd {ι : Type*} (w : ι → ℕ)
    {p F : MvPolynomial ι ℂ} (hD : 0 < lfDegree w p)
    (hd : lfInitial w F ∣ lfInitial w p) :
    ∃ H : MvPolynomial ι ℂ, lfDegree w (p - F * H) < lfDegree w p := by
  classical
  obtain ⟨H, hH⟩ := hd
  have hP : lfScale w p ≠ 0 := by
    intro hz
    simpa [lfDegree, hz] using hD
  have hp : lfInitial w p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hf : lfInitial w F ≠ 0 := fun h => hp (by rw [hH, h, zero_mul])
  have hF : lfScale w F ≠ 0 := fun h => hf (by simp [lfInitial, h])
  have prodEq :
      Polynomial.C (lfInitial w p) * Polynomial.X ^ lfDegree w p =
        (Polynomial.C (lfInitial w F) * Polynomial.X ^ lfDegree w F) * lfScale w H := by
    calc
      _ = lfScale w (lfInitial w p) := (lfScale_initial w p).symm
      _ = _ := by rw [hH, map_mul, lfScale_initial]
  have mn (x : MvPolynomial ι ℂ) (d : ℕ) (hx : x ≠ 0) :
      (Polynomial.C x * Polynomial.X ^ d : Polynomial (MvPolynomial ι ℂ)) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hx) (pow_ne_zero _ Polynomial.X_ne_zero)
  have md (x : MvPolynomial ι ℂ) (d : ℕ) (hx : x ≠ 0) :
      (Polynomial.C x * Polynomial.X ^ d : Polynomial (MvPolynomial ι ℂ)).natDegree = d := by
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hx)
      (pow_ne_zero _ Polynomial.X_ne_zero)]
    simp
  have hh : lfScale w H ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at prodEq
    exact mn _ _ hp prodEq
  have sameD : (lfScale w (F * H)).natDegree = (lfScale w p).natDegree := by
    have e := congrArg Polynomial.natDegree prodEq
    rw [Polynomial.natDegree_mul (mn _ _ hf) hh, md _ _ hp, md _ _ hf] at e
    rw [map_mul, Polynomial.natDegree_mul hF hh]
    exact e.symm
  have sameL : (lfScale w p).leadingCoeff = (lfScale w (F * H)).leadingCoeff := by
    rw [map_mul, Polynomial.leadingCoeff_mul]
    simpa [Polynomial.leadingCoeff_mul, lfInitial] using
      congrArg Polynomial.leadingCoeff prodEq
  refine ⟨H, ?_⟩
  change (lfScale w (p - F * H)).natDegree < (lfScale w p).natDegree
  rw [map_sub]
  have hle := Polynomial.natDegree_sub_le (lfScale w p) (lfScale w (F * H))
  rw [sameD, max_self] at hle
  apply lt_of_le_of_ne hle
  intro he
  have hn : lfScale w p - lfScale w (F * H) ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at he
    exact (Nat.ne_of_gt hD) he.symm
  apply (Polynomial.leadingCoeff_ne_zero.mpr hn)
  change (lfScale w p - lfScale w (F * H)).coeff
    (lfScale w p - lfScale w (F * H)).natDegree = 0
  rw [he, Polynomial.coeff_sub, sub_eq_zero]
  simpa only [Polynomial.leadingCoeff, sameD] using sameL

theorem lf_bounded_lift {ι A : Type*} [CommRing A] [Algebra ℂ A]
    (w : ι → ℕ) (ρ : MvPolynomial ι ℂ →ₐ[ℂ] A)
    (F : MvPolynomial ι ℂ) (hF : ρ F = 0) (y : A) (B : ℕ)
    (hbad : ∀ p, ρ p = y → B < lfDegree w p → lfInitial w F ∣ lfInitial w p)
    (hy : ∃ p, ρ p = y) :
    ∃ p, ρ p = y ∧ lfDegree w p ≤ B := by
  obtain ⟨p₀, hp₀⟩ := hy
  suffices lift : ∀ d : ℕ, ∀ p, lfDegree w p = d → ρ p = y →
      ∃ q, ρ q = y ∧ lfDegree w q ≤ B from lift _ p₀ rfl hp₀
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hd hp
    by_cases h : lfDegree w p ≤ B
    · exact ⟨p, hp, h⟩
    have hgt := Nat.lt_of_not_ge h
    obtain ⟨H, hH⟩ := lf_lower_of_initial_dvd w
      (lt_of_le_of_lt (Nat.zero_le B) hgt) (hbad p hp hgt)
    exact ih _ (lt_of_lt_of_eq hH hd) _ rfl
      (by rw [map_sub, map_mul, hF, zero_mul, sub_zero, hp])
```
