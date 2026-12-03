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
  simp [calV, calAt, calW]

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
  · simp [calAt, calLift, hx, calW]

noncomputable def calDescent (m : ℕ) : CalQ m →ₐ[ℂ] CalBase := by
  have hk : Ideal.span {calF m} ≤ RingHom.ker (calAt m).toRingHom := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact RingHom.mem_ker.mpr (calAt_F m)
  exact Ideal.Quotient.liftₐ _ (calAt m) (fun a ha => RingHom.mem_ker.mp (hk ha))

theorem calDescent_comp (m : ℕ) :
    (calDescent m).comp (calQuot m) = calAt m :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem calDescent_q (m : ℕ) (p : CalRing) :
    calDescent m (calQuot m p) = calAt m p :=
  DFunLike.congr_fun (calDescent_comp m) p

theorem calF_quotient (m : ℕ) : QuotientIsPolynomialRing 3 (calF m) := by
  refine ⟨AlgEquiv.ofAlgHom (calDescent m) (calLift m) ?_ ?_⟩
  · ext i
    fin_cases i <;> simp [calLift, calDescent_q, calAt_W, calAt_V]
  · apply Ideal.Quotient.algHom_ext ℂ
    change (calLift m).comp ((calDescent m).comp (calQuot m)) = calQuot m
    rw [calDescent_comp, calLift_at]



end Problem
