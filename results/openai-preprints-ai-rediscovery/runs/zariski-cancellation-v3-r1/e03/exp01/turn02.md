```lean
private theorem descent_chain
    {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (δ : Derivation B R R) (h : R) (hδ : δ h = 1) (F : Polynomial B) :
    δ (Polynomial.aeval h F) = Polynomial.aeval h (Polynomial.derivative F) := by
  let good := fun G : Polynomial B =>
    δ (Polynomial.aeval h G) = Polynomial.aeval h (Polynomial.derivative G)
  have hc (b : B) : good (Polynomial.C b) := by simp [good]
  have hx : good Polynomial.X := by simp [good, hδ]
  have hm {G H : Polynomial B} (hg : good G) (hh : good H) : good (G * H) := by
    dsimp only [good] at *
    rw [map_mul, Derivation.leibniz, hg, hh, Polynomial.derivative_mul]
    simp [smul_eq_mul, mul_comm, add_comm]
  have hpow (k : ℕ) : good (Polynomial.X ^ k) := by
    induction k with
    | zero => simpa using hc 1
    | succ k ih => simpa [pow_succ] using hm ih hx
  induction F using Polynomial.induction_on' with
  | add G H hg hh => simp [hg, hh]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact hm (hc b) (hpow n)

private theorem descent_origin
    {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (o : R →ₐ[B] B) (h : R) (ho : o h = 0) (F : Polynomial B) :
    o (Polynomial.aeval h F) = F.coeff 0 := by
  induction F using Polynomial.induction_on' with
  | add G H hg hh => simp [hg, hh]
  | monomial n b =>
    cases n <;> simp [← Polynomial.C_mul_X_pow_eq_monomial, ho]

private theorem descent_coeff
    {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (units : ∀ n : ℕ, IsUnit ((n : B) + 1))
    (δ : Derivation B R R) (o : R →ₐ[B] B) (h : R) (hδ : δ h = 1) (ho : o h = 0)
    (b : B) (F : Polynomial B) (hb : algebraMap B R b ∣ Polynomial.aeval h F)
    (k : ℕ) : b ∣ F.coeff k := by
  induction k generalizing F with
  | zero =>
    have H := map_dvd o hb
    simpa [descent_origin o h ho, AlgHom.commutes] using H
  | succ k ih =>
    obtain ⟨r, hr⟩ := hb
    have H : algebraMap B R b ∣ Polynomial.aeval h F.derivative := by
      refine ⟨δ r, ?_⟩
      rw [← descent_chain δ h hδ, hr, Derivation.leibniz, δ.map_algebraMap]
      simp [smul_eq_mul]
    have Hk := ih F.derivative H
    rw [Polynomial.coeff_derivative] at Hk
    exact (units k).dvd_mul_right.mp Hk

private theorem descent_clear
    {B R : Type*} [CommRing B] [CommRing R] [IsDomain R] [Algebra B R]
    (units : ∀ n : ℕ, IsUnit ((n : B) + 1))
    (δ : Derivation B R R) (o : R →ₐ[B] B) (h : R) (hδ : δ h = 1) (ho : o h = 0)
    (b : B) (hb : algebraMap B R b ≠ 0) (f : R) (F : Polynomial B)
    (hf : algebraMap B R b * f = Polynomial.aeval h F) :
    ∃ G : Polynomial B, f = Polynomial.aeval h G := by
  have hd : algebraMap B R b ∣ Polynomial.aeval h F := ⟨f, hf.symm⟩
  obtain ⟨G, hG⟩ := (Polynomial.C_dvd_iff_dvd_coeff b F).mpr
    (descent_coeff units δ o h hδ ho b F hd)
  refine ⟨G, mul_left_cancel₀ hb ?_⟩
  rw [hf, hG, map_mul, Polynomial.aeval_C]
```
