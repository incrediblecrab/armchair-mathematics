```lean
namespace BoundaryFactor

noncomputable def line {ι : Type} (e : ι → ℝ) :
    MvPolynomial ι ℝ →+* Polynomial (MvPolynomial ι ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.C (e i)) * Polynomial.X -
      Polynomial.C (MvPolynomial.X i))

private noncomputable def twist {ι : Type} (e : ι → ℝ) :
    Polynomial (MvPolynomial ι ℝ) →+* Polynomial (MvPolynomial ι ℝ) :=
  Polynomial.eval₂RingHom (line e) Polynomial.X

private theorem line_C {ι : Type} (e : ι → ℝ) (r : ℝ) :
    line e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  simp [line]

private theorem line_X {ι : Type} (e : ι → ℝ) (i : ι) :
    line e (MvPolynomial.X i) =
      Polynomial.C (MvPolynomial.C (e i)) * Polynomial.X -
        Polynomial.C (MvPolynomial.X i) := by
  simp [line]

private theorem twist_C {ι : Type} (e : ι → ℝ) (a : MvPolynomial ι ℝ) :
    twist e (Polynomial.C a) = line e a := by
  simp [twist]

private theorem twist_X {ι : Type} (e : ι → ℝ) :
    twist e Polynomial.X = Polynomial.X := by
  simp [twist]

private theorem twist_line {ι : Type} (e : ι → ℝ) (p : MvPolynomial ι ℝ) :
    twist e (line e p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [line_C, twist_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hi : twist e (line e (MvPolynomial.X i)) = Polynomial.C (MvPolynomial.X i) := by
      simp only [line_X, map_sub, map_mul, twist_C, twist_X, line_C]
      ring
    simp only [map_mul, hp, hi]

private theorem twist_twice {ι : Type} (e : ι → ℝ) (D : Polynomial (MvPolynomial ι ℝ)) :
    twist e (twist e D) = D := by
  induction D using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, twist_C, twist_X, twist_line]

private theorem line_irreducible {ι : Type} (e : ι → ℝ) {p : MvPolynomial ι ℝ}
    (hp : Irreducible p) : Irreducible (line e p) := by
  classical
  have hC : Irreducible (Polynomial.C p) := by
    first
    | exact Polynomial.irreducible_C_iff.mpr hp
    | exact Polynomial.irreducible_C.mpr hp
    | exact Polynomial.irreducible_C hp
    | exact (Polynomial.prime_C_iff.mpr hp.prime).irreducible
    | exact?
  refine ⟨?_, ?_⟩
  · intro hu
    apply hC.not_isUnit
    rw [← twist_line e p]
    exact hu.map (twist e)
  · intro a b hab
    have hc := congrArg (twist e) hab
    rw [twist_line, map_mul] at hc
    rcases hC.isUnit_or_isUnit hc with h | h
    · left
      simpa only [twist_twice] using h.map (twist e)
    · right
      simpa only [twist_twice] using h.map (twist e)

/-- For irreducible `p`, a common generic-line factor forces divisibility in the
original multivariate ring. `line` is definitionally `rayObstructionSymbol`, so
`rayObstruction_not_coprime` supplies the last hypothesis for equal cones. -/
theorem dvd_of_generic_not_coprime {ι : Type} (e : ι → ℝ) (p q : MvPolynomial ι ℝ)
    (hp : Irreducible p)
    (hn : ¬ IsCoprime
      ((line e p).map (algebraMap (MvPolynomial ι ℝ) (FractionRing (MvPolynomial ι ℝ))))
      ((line e q).map (algebraMap (MvPolynomial ι ℝ) (FractionRing (MvPolynomial ι ℝ))))) :
    p ∣ q := by
  classical
  let R := MvPolynomial ι ℝ
  let F := FractionRing R
  let f := algebraMap R F
  let S := line e p
  let T := line e q
  change ¬ IsCoprime (S.map f) (T.map f) at hn
  have hS : Irreducible S := line_irreducible e hp
  have hnu : ¬ IsUnit (S.map f) := by
    rintro ⟨u, hu⟩
    apply hn
    refine ⟨(↑(u⁻¹) : Polynomial F), 0, ?_⟩
    simp [← hu]
  have hprim : S.IsPrimitive := by
    intro r hr
    obtain ⟨D, hD⟩ := hr
    rcases hS.isUnit_or_isUnit hD with h | h
    · simpa using h.map (Polynomial.evalRingHom (0 : R))
    · exfalso
      have hr0 : r ≠ 0 := by
        intro hz
        exact hS.ne_zero (by simpa [hz] using hD)
      have hf : f r ≠ 0 := by
        intro hz
        apply hr0
        apply IsFractionRing.injective R F
        change f r = f 0
        simpa only [map_zero] using hz
      apply hnu
      rw [hD, Polynomial.map_mul, Polynomial.map_C]
      exact ((isUnit_iff_ne_zero.mpr hf).map (Polynomial.C : F →+* Polynomial F)).mul
        (h.map (Polynomial.mapRingHom f))
  have hSf : Irreducible (S.map f) := by
    first
    | exact (hprim.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hS
    | exact (hprim.irreducible_iff_irreducible_map_fraction_map F).mp hS
    | exact (hprim.irreducible_iff_irreducible_map_fraction_map (K := F)).mpr hS
    | exact?
  have hdF : S.map f ∣ T.map f := by
    by_contra h
    apply hn
    have hr := hSf.isRelPrime_iff_not_dvd.mpr h
    first
    | exact hr.isCoprime
    | exact isCoprime_iff_isRelPrime.mpr hr
    | exact hSf.isCoprime_iff_not_dvd.mpr h
    | exact?
  have hd : S ∣ T := hprim.dvd_of_fraction_map_dvd_fraction_map (K := F) hdF
  have hc := map_dvd (twist e) hd
  change twist e (line e p) ∣ twist e (line e q) at hc
  rw [twist_line, twist_line] at hc
  simpa using (Polynomial.C_dvd_iff_dvd_coeff p (Polynomial.C q)).mp hc 0

end BoundaryFactor
```
