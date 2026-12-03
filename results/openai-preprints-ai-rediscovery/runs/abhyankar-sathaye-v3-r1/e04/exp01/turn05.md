```lean
#check Ideal.le_jacobson
#check Ideal.jacobson_le
#check Ideal.mem_jacobson_iff
#check Nat.exists_infinite_primes
#check Int.natAbs_dvd_natAbs
#check Int.natAbs_pos
#check MvPolynomial.bind₁_monomial
#check MvPolynomial.aeval_monomial
#check MvPolynomial.aeval_eq_eval
#check MvPolynomial.constantCoeff_map
#check MvPolynomial.coeff_zero_eq_constantCoeff

theorem scalarObstruction_intJacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  refine le_antisymm ?_ I.le_jacobson
  by_cases hb : I = ⊥
  · subst I
    intro x hx
    apply Ideal.mem_bot.mpr
    by_contra hx0
    obtain ⟨p, hlarge, hprime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    letI : Fact p.Prime := ⟨hprime⟩
    let J : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hle : (⊥ : Ideal ℤ).jacobson ≤ J := by
      apply sInf_le
      exact ⟨bot_le, Int.ideal_span_isMaximal_of_prime p⟩
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hle hx : x ∈ J)
    have hd : p ∣ x.natAbs := ⟨k.natAbs, by simp [hk, Int.natAbs_mul]⟩
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hx0) (by omega)) hd
  · apply sInf_le
    exact ⟨le_rfl, hI.isMaximal hb⟩

theorem scalarObstruction_finiteResidue (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (I : Ideal A) [I.IsMaximal] : Finite (A ⧸ I) := by
  letI := Ideal.Quotient.field I
  let K := A ⧸ I
  haveI : IsJacobsonRing ℤ := scalarObstruction_intJacobson
  haveI : Algebra.FiniteType ℤ K :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ I) (Ideal.Quotient.mkₐ_surjective ℤ I)
  haveI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · letI : Fact p.Prime := ⟨hprime⟩
    letI := ZMod.algebra K p
    haveI : Module.Finite (ZMod p) K := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) K
    exact Module.finite_of_finite (ZMod p) (M := K)
  · letI := CharP.charP_to_charZero K
    exact (Int.not_isField (isField_of_isIntegral_of_isField (S := K)
      (show Function.Injective (algebraMap ℤ K) from Int.cast_injective) (Field.toIsField K))).elim

open MvPolynomial

structure FiberChart {R σ τ : Type*} [CommRing R] (F : MvPolynomial σ R) where
  a : σ → MvPolynomial τ R
  b : τ → MvPolynomial σ R
  H : σ → MvPolynomial σ R
  vanish : bind₁ a F = 0
  leftInv : ∀ j, bind₁ a (b j) = X j
  rightMod : ∀ i, X i - bind₁ b (a i) = F * H i

def FiberChart.pointEquiv {R σ τ : Type*} [CommRing R] {F : MvPolynomial σ R}
    (c : FiberChart (τ := τ) F) : (τ → R) ≃ {v : σ → R // aeval v F = 0} where
  toFun t := ⟨fun i => aeval t (c.a i), by rw [← aeval_bind₁, c.vanish, map_zero]⟩
  invFun v j := aeval v.val (c.b j)
  left_inv t := by
    funext j
    change aeval (fun i => aeval t (c.a i)) (c.b j) = t j
    rw [← aeval_bind₁, c.leftInv, aeval_X]
  right_inv v := by
    apply Subtype.ext
    funext i
    change aeval (fun j => aeval v.val (c.b j)) (c.a i) = v.val i
    have h := congrArg (aeval v.val) (c.rightMod i)
    simp only [map_sub, aeval_X, map_mul, v.property, zero_mul] at h
    rw [← aeval_bind₁]
    exact (sub_eq_zero.mp h).symm
```
