import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


abbrev CalRing := MvPolynomial (Fin 3) ℂ
abbrev CalBase := MvPolynomial (Fin 2) ℂ

noncomputable def calW (m : ℕ) : CalRing :=
  MvPolynomial.X 2 + MvPolynomial.X 0 ^ m

noncomputable def calV (m : ℕ) : CalRing :=
  MvPolynomial.X 1 + calW m ^ m

noncomputable def calF (m : ℕ) : CalRing :=
  MvPolynomial.X 0 + calV m ^ m

abbrev CalQ (m : ℕ) := CalRing ⧸ Ideal.span {calF m}

noncomputable def calQuot (m : ℕ) : CalRing →ₐ[ℂ] CalQ m :=
  Ideal.Quotient.mkₐ ℂ _

noncomputable def calAt (m : ℕ) : CalRing →ₐ[ℂ] CalBase :=
  let x : CalBase := -(MvPolynomial.X 1 ^ m)
  MvPolynomial.aeval
    ![x, MvPolynomial.X 1 - MvPolynomial.X 0 ^ m, MvPolynomial.X 0 - x ^ m]

noncomputable def calLift (m : ℕ) : CalBase →ₐ[ℂ] CalQ m :=
  MvPolynomial.aeval ![calQuot m (calW m), calQuot m (calV m)]

theorem calAt_W (m : ℕ) : calAt m (calW m) = MvPolynomial.X 0 := by
  simp [calAt, calW]

theorem calAt_V (m : ℕ) : calAt m (calV m) = MvPolynomial.X 1 := by
  simp [calV, calAt_W, calAt, calW]

theorem calAt_F (m : ℕ) : calAt m (calF m) = 0 := by
  simp [calF, calAt, calV, calW]

theorem calLift_at (m : ℕ) : (calLift m).comp (calAt m) = calQuot m := by
  have h : calQuot m (calF m) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)
  simp only [calF, map_add, map_pow] at h
  have hx : -(calQuot m (calV m) ^ m) = calQuot m (MvPolynomial.X 0) := by
    linear_combination -h
  ext i
  fin_cases i
  · simpa [calAt, calLift] using hx
  · simp [calAt, calLift, calV]
  · simpa [calAt, calLift, hx, calW]

#check Ideal.Quotient.liftₐ
#check Ideal.Quotient.liftₐ_apply
#check Ideal.Quotient.liftₐ_comp
#check Ideal.Quotient.algHom_ext
#check Ideal.Quotient.mk_surjective
#check Ideal.span_le
#check Set.singleton_subset_iff
#check RingHom.mem_ker



end Problem
