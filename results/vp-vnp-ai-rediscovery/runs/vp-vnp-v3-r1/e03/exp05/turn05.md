```lean
namespace PathBudget

noncomputable def parameters {K : Type} [Field K] {s : ℕ} (c : Fin s → K) :
    MvPolynomial (Fin s) ℤ →+* K := eval₂Hom (Int.castRingHom K) c

def Point {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ)) (K : Type) [Field K] : Prop :=
  ∃ c : Fin s → K, ∀ q ∈ S, parameters c q = 0

theorem clear_unit {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ))
    (hu : 1 ∈ (Ideal.span S).map (map (Int.castRingHom ℚ))) :
    ∃ D : ℤ, D ≠ 0 ∧ C D ∈ Ideal.span S := by
  let A := MvPolynomial (Fin s) ℤ
  let B := MvPolynomial (Fin s) ℚ
  letI : Algebra A B := (MvPolynomial.map (σ := Fin s) (Int.castRingHom ℚ)).toAlgebra
  let M : Submonoid A := (nonZeroDivisors ℤ).map C
  haveI : IsLocalization M B := MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  change (1 : B) ∈ (Ideal.span S).map (algebraMap A B) at hu
  obtain ⟨⟨a, b⟩, hab⟩ := (IsLocalization.mem_map_algebraMap_iff M B).mp hu
  rw [one_mul] at hab
  have hi : Function.Injective (algebraMap A B) :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  obtain ⟨D, hD, hDb⟩ := b.property
  refine ⟨D, mem_nonZeroDivisors_iff_ne_zero.mp hD, ?_⟩
  have he : C D = (a : A) := hDb.trans (hi hab)
  rw [he]
  exact a.property

theorem integral_reduction (A : Type) [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsIntegral ℤ A] (p : ℕ) [Fact p.Prime] :
    Nonempty (A →+* AlgebraicClosure (ZMod p)) := by
  classical
  let f := Int.castRingHom (ZMod p)
  let P := RingHom.ker f
  have hsurj : Function.Surjective f := ZMod.intCast_surjective
  haveI : P.IsMaximal := RingHom.ker_isMaximal_of_surjective f hsurj
  have hbot : (⊥ : Ideal A).under ℤ ≤ P := by
    intro z hz
    change (z : A) = 0 at hz
    simp [Int.cast_eq_zero.mp hz]
  obtain ⟨Q, _, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A) hbot
  haveI : Q.IsPrime := hQ
  let J := Q.under ℤ
  have hJ : J = P := he
  haveI : J.IsMaximal := hJ ▸ (inferInstance : P.IsMaximal)
  letI : Field (ℤ ⧸ J) := Ideal.Quotient.field J
  let g : ℤ ⧸ J →+* ZMod p := Ideal.Quotient.lift J f (by
    intro z hz
    change z ∈ P
    rwa [← hJ])
  letI : Algebra (ℤ ⧸ J) (AlgebraicClosure (ZMod p)) :=
    ((algebraMap (ZMod p) _).comp g).toAlgebra
  let φ : (A ⧸ Q) →ₐ[ℤ ⧸ J] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  exact ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q)⟩

theorem clear_tuple {s : ℕ} {A K L : Type} [CommRing A] [Field K] [Field L]
    (ι : A →+* K) (ρ : A →+* L) (u : A) (b : Fin s → A) (c : Fin s → K)
    (d : Fin s → L) (hc : ∀ i, c i * ι u = ι (b i)) (hd : ∀ i, d i * ρ u = ρ (b i))
    (q : MvPolynomial (Fin s) ℤ) :
    ∃ (n : ℕ) (a : A), parameters c q * ι u ^ n = ι a ∧
      parameters d q * ρ u ^ n = ρ a := by
  have pC {T : Type} [Field T] (e : Fin s → T) (z : ℤ) :
      parameters e (C z) = (z : T) := eval₂_C ..
  have pX {T : Type} [Field T] (e : Fin s → T) (i : Fin s) :
      parameters e (X i) = e i := eval₂_X ..
  induction q using MvPolynomial.induction_on with
  | C z =>
    exact ⟨0, (z : A), by simp only [pC, pow_zero, mul_one, map_intCast],
      by simp only [pC, pow_zero, mul_one, map_intCast]⟩
  | add q r hq hr =>
    obtain ⟨n,a,h1,h2⟩ := hq
    obtain ⟨m,b',h3,h4⟩ := hr
    have H {T : Type} [Field T] (f : A →+* T) (x y : T)
        (hx : x * f u ^ n = f a) (hy : y * f u ^ m = f b') :
        (x+y) * f u ^ (n+m) = f (a*u^m+b'*u^n) := by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hx, ← hy, pow_add]
      ring
    exact ⟨n+m, _, by rw [map_add]; exact H ι _ _ h1 h3,
      by rw [map_add]; exact H ρ _ _ h2 h4⟩
  | mul_X q i hq =>
    obtain ⟨n,a,h1,h2⟩ := hq
    have H {T : Type} [Field T] (f : A →+* T) (x y : T)
        (hx : x * f u ^ n = f a) (hy : y * f u = f (b i)) :
        (x*y) * f u ^ (n+1) = f (a*b i) := by
      rw [map_mul, ← hx, ← hy, pow_succ]
      ring
    exact ⟨n+1, _, by rw [map_mul, pX]; exact H ι _ _ h1 (hc i),
      by rw [map_mul, pX]; exact H ρ _ _ h2 (hd i)⟩

theorem good_integer {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ))
    (h : Point S (AlgebraicClosure ℚ)) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ D →
      Point S (AlgebraicClosure (ZMod p)) := by
  classical
  let K := AlgebraicClosure ℚ
  let A := integralClosure ℤ K
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  haveI : IsLocalization M K := IsIntegralClosure.isLocalization ℤ ℚ K A
  obtain ⟨c, hc⟩ := h
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples M Finset.univ c
  obtain ⟨D, hD, hDu⟩ := u.property
  have he (i : Fin s) : ∃ a : A, c i * algebraMap A K (u : A) = algebraMap A K a := by
    obtain ⟨a, ha⟩ := hu i (Finset.mem_univ _)
    exact ⟨a, by simpa only [Algebra.smul_def, mul_comm] using ha.symm⟩
  choose b hb using he
  refine ⟨D, mem_nonZeroDivisors_iff_ne_zero.mp hD, ?_⟩
  intro p hp hbad
  let L := AlgebraicClosure (ZMod p)
  obtain ⟨ρ⟩ := integral_reduction A p
  have hρ : ρ (u : A) ≠ 0 := by
    rw [← hDu]
    change ρ (D : A) ≠ 0
    rw [map_intCast]
    intro hz
    have hh : algebraMap (ZMod p) L (D : ZMod p) = algebraMap (ZMod p) L 0 := by
      simpa only [map_intCast, map_zero] using hz
    exact hbad ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp ((algebraMap (ZMod p) L).injective hh))
  let d (i : Fin s) := ρ (b i) / ρ (u : A)
  have hd (i : Fin s) : d i * ρ (u : A) = ρ (b i) := div_mul_cancel₀ _ hρ
  refine ⟨d, fun q hq => ?_⟩
  obtain ⟨n,a,h1,h2⟩ := clear_tuple (algebraMap A K) ρ (u : A) b c d hb hd q
  rw [hc q hq, zero_mul] at h1
  have ha : a = 0 := Subtype.ext (h1.symm : (a : K) = 0)
  rw [ha, map_zero] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hρ)

end PathBudget

#check @MvPolynomial.isLocalization
#check integralClosure.isIntegral
#check Finite.exists_infinite_fiber
#check Finset.prod_ne_zero_iff
#check Int.natAbs_dvd_natAbs
#check Int.le_of_dvd
#check Nat.exists_infinite_primes
```
