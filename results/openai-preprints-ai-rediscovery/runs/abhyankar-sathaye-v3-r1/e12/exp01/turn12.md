```lean
open scoped Polynomial
open MvPolynomial

theorem mate_axis_degree_obstruction {K : Type*} [Field K]
    (a b c d : K) (hd : d ≠ 0) (U V : K[X])
    (h : Polynomial.C a * (U + (U * V)^2) +
         Polynomial.C b * (V + (U * V)^3) + Polynomial.C c * (U * V) =
         Polynomial.C d) :
    U.natDegree = 0 ∧ V.natDegree = 0 := by
  have flat (t : K) (Z : K[X]) (e : Polynomial.C t * Z = Polynomial.C d) :
      Z.natDegree = 0 := by
    have hz : Z ∣ Polynomial.C d := e ▸ dvd_mul_left Z (Polynomial.C t)
    simpa only [Polynomial.natDegree_C, Nat.le_zero] using
      Polynomial.natDegree_le_of_dvd hz (Polynomial.C_ne_zero.mpr hd)
  by_cases hU : U = 0
  · subst U
    exact ⟨by simp, flat b V (by simpa using h)⟩
  by_cases hV : V = 0
  · subst V
    exact ⟨flat a U (by simpa using h), by simp⟩
  let W := U * V
  have hw : W ≠ 0 := mul_ne_zero hU hV
  have dw : W.natDegree = U.natDegree + V.natDegree :=
    Polynomial.natDegree_mul hU hV
  have sc (t : K) (Z : K[X]) : (Polynomial.C t * Z).natDegree ≤ Z.natDegree := calc
    _ ≤ (Polynomial.C t).natDegree + Z.natDegree := Polynomial.natDegree_mul_le
    _ = _ := by simp
  have pw (t : K) (ht : t ≠ 0) (n : ℕ) :
      (Polynomial.C t * W^n).natDegree = n * W.natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr ht) (pow_ne_zero _ hw),
      Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow]
  let S := Polynomial.C d -
    (Polynomial.C a * U + Polynomial.C b * V + Polynomial.C c * W)
  have ds : S.natDegree ≤ W.natDegree := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        exact max_le ((sc a U).trans (by omega)) ((sc b V).trans (by omega))
      · exact sc c W
  change Polynomial.C a * (U + W^2) + Polynomial.C b * (V + W^3) +
    Polynomial.C c * W = Polynomial.C d at h
  have eqn : Polynomial.C b * W^3 = S - Polynomial.C a * W^2 := by
    dsimp only [S]
    linear_combination h
  suffices z : W.natDegree = 0 by omega
  by_cases hb : b = 0
  · have eq₂ : S = Polynomial.C a * W^2 :=
      sub_eq_zero.mp (by simpa only [hb, map_zero, zero_mul] using eqn.symm)
    by_cases ha : a = 0
    · exact flat c W (by simpa only [ha, hb, map_zero, zero_mul, zero_add] using h)
    · rw [eq₂, pw a ha 2] at ds
      omega
  · have bound := Polynomial.natDegree_sub_le S (Polynomial.C a * W^2)
    rw [← eqn, pw b hb 3] at bound
    have small := sc a (W^2)
    rw [Polynomial.natDegree_pow] at small
    omega

theorem mate_no_linear_axis_line (a b c d : ℂ) (hd : d ≠ 0) :
    ¬ QuotientIsPolynomialRing 2
      (C a * (X 0 + (X 0 * X 1)^2) + C b * (X 1 + (X 0 * X 1)^3) +
       C c * (X 0 * X 1) - C d) := by
  rintro ⟨e⟩
  let R := MvPolynomial (Fin 2) ℂ
  let x : R := X 0
  let y : R := X 1
  let f := C a * (x + (x*y)^2) + C b * (y + (x*y)^3) + C c * (x*y) - C d
  let I := Ideal.span {f}
  let q := Ideal.Quotient.mkₐ ℂ I
  let s : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ[X] := aeval (fun _ => Polynomial.X)
  let ρ := (s.comp e.toAlgHom).comp q
  have hc (z : ℂ) : ρ (C z) = Polynomial.C z := ρ.commutes z
  have hq : q f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
  have h : ρ f = 0 := by
    change s (e (q f)) = 0
    rw [hq, map_zero, map_zero]
  dsimp only [f] at h
  simp only [map_sub, map_add, map_mul, map_pow, hc, sub_eq_zero] at h
  obtain ⟨hx, hy⟩ := mate_axis_degree_obstruction a b c d hd (ρ x) (ρ y) h
  have allflat (p : R) : (ρ p).natDegree = 0 := by
    induction p using MvPolynomial.induction_on with
    | C z => rw [hc, Polynomial.natDegree_C]
    | add p t hp ht =>
      rw [map_add]
      exact Nat.eq_zero_of_le_zero (by
        simpa only [hp, ht, max_self] using Polynomial.natDegree_add_le (ρ p) (ρ t))
    | mul_X p i hp =>
      have hi : (ρ (X i)).natDegree = 0 := by
        have hcase : i = 0 ∨ i = 1 := by fin_cases i <;> decide
        rcases hcase with h | h <;> subst i
        · exact hx
        · exact hy
      rw [map_mul]
      exact Nat.eq_zero_of_le_zero (calc
        _ ≤ (ρ p).natDegree + (ρ (X i)).natDegree := Polynomial.natDegree_mul_le
        _ = 0 := by rw [hp, hi, zero_add])
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective ℂ I (e.symm (X (0 : Fin 1)))
  have he : ρ p = Polynomial.X := by
    change s (e (q p)) = Polynomial.X
    rw [show q p = e.symm (X (0 : Fin 1)) from hp, AlgEquiv.apply_symm_apply]
    exact aeval_X _ _
  have bad := allflat p
  rw [he, Polynomial.natDegree_X] at bad
  exact Nat.one_ne_zero bad

theorem mate_obstructed_axes_coordinate :
    IsCoordinate 3
      (X 0 - (X 1 - (X 0)^2) * (X 2 - (X 0)^3) : MvPolynomial (Fin 3) ℂ) := by
  let R := MvPolynomial (Fin 3) ℂ
  let z : R := X 0
  let x : R := X 1
  let y : R := X 2
  let A : R →ₐ[ℂ] R := aeval ![z, x-z^2, y-z^3]
  let B : R →ₐ[ℂ] R := aeval ![z, x+z^2, y+z^3]
  have az : A z = z := aeval_X _ _
  have ax : A x = x-z^2 := aeval_X _ _
  have ay : A y = y-z^3 := aeval_X _ _
  have bz : B z = z := aeval_X _ _
  have bx : B x = x+z^2 := aeval_X _ _
  have by' : B y = y+z^3 := aeval_X _ _
  have ab : A.comp B = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg A bz).trans az
    · change A (B x) = x
      rw [bx, map_add, map_pow, az, ax, sub_add_cancel]
    · change A (B y) = y
      rw [by', map_add, map_pow, az, ay, sub_add_cancel]
  have ba : B.comp A = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg B az).trans bz
    · change B (A x) = x
      rw [ax, map_sub, map_pow, bz, bx, add_sub_cancel_right]
    · change B (A y) = y
      rw [ay, map_sub, map_pow, bz, by', add_sub_cancel_right]
  obtain ⟨T, hT⟩ := Problem.axis_affine_equiv (n := 2) (1 : ℂ) one_ne_zero (X 0 * X 1)
  have ht : T z = z - x*y := by
    simpa only [map_one, one_mul, map_mul, rename_X] using hT
  refine ⟨T.trans (AlgEquiv.ofAlgHom A B ab ba), 0, ?_⟩
  change A (T z) = z - (x-z^2)*(y-z^3)
  rw [ht, map_sub, map_mul, az, ax, ay]
```
