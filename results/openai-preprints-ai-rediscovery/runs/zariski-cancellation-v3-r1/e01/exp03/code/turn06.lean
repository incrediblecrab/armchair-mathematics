import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


private abbrev FourPoly := MvPolynomial (Fin 4) ℂ
private abbrev ThreePoly := MvPolynomial (Fin 3) ℂ

private noncomputable def sliceChart (N : ℕ) : FourPoly ≃ₐ[ℂ] FourPoly := by
  let x : Fin 4 → FourPoly := MvPolynomial.X
  let a := x 1 + x 0 ^ N
  let b := x 2 + a ^ N
  let f : FourPoly →ₐ[ℂ] FourPoly :=
    MvPolynomial.aeval ![x 0, x 1 - x 0 ^ N, x 2 - x 1 ^ N, x 3 - x 2 ^ N]
  let g : FourPoly →ₐ[ℂ] FourPoly :=
    MvPolynomial.aeval ![x 0, a, b, x 3 + b ^ N]
  apply AlgEquiv.ofAlgHom f g <;> apply MvPolynomial.algHom_ext <;> intro i <;>
    fin_cases i <;> simp [f, g, a, b, x]

private noncomputable def splitEquiv (N : ℕ) : FourPoly ≃ₐ[ℂ] Polynomial ThreePoly :=
  (sliceChart N).symm.trans (MvPolynomial.finSuccEquiv ℂ 3)

private noncomputable def orbitMap {m : ℕ} (N : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.X ^ (N ^ i.val))

private noncomputable def atOrigin : ThreePoly →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun _ => (0 : ℂ))

private theorem orbit_after_chart (N : ℕ) :
    (orbitMap N).comp (sliceChart N).toAlgHom =
      (Polynomial.mapAlgHom atOrigin).comp (MvPolynomial.finSuccEquiv ℂ 3).toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [orbitMap, sliceChart, AlgEquiv.ofAlgHom_apply, atOrigin,
      show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
      show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
      MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, pow_succ, pow_mul]

private theorem orbit_via_split (N : ℕ) (p : FourPoly) :
    orbitMap N p = Polynomial.mapAlgHom atOrigin (splitEquiv N p) := by
  have h := DFunLike.congr_fun (orbit_after_chart N) ((sliceChart N).symm p)
  simpa [splitEquiv] using h

private noncomputable def chartD (N : ℕ) (p : FourPoly) : FourPoly :=
  (splitEquiv N).symm (Polynomial.derivative (splitEquiv N p))

private theorem chartD_kernel_orbit {N : ℕ} {p : FourPoly} (hp : chartD N p = 0) :
    ∃ c : ℂ, orbitMap N p = Polynomial.C c := by
  have hd : Polynomial.derivative (splitEquiv N p) = 0 := by
    simpa [chartD] using congrArg (splitEquiv N) hp
  have hc := Polynomial.eq_C_of_derivative_eq_zero hd
  refine ⟨atOrigin ((splitEquiv N p).coeff 0), ?_⟩
  rw [orbit_via_split]
  conv_lhs => rw [hc]
  simp

private theorem chartD_locally_nilpotent (N : ℕ) (p : FourPoly) :
    ∃ k : ℕ, (chartD N)^[k] p = 0 := by
  have h : Function.Semiconj (splitEquiv N) (chartD N) Polynomial.derivative := by
    intro q
    simp [chartD]
  let k := (splitEquiv N p).natDegree + 1
  refine ⟨k, (splitEquiv N).injective ?_⟩
  rw [h.iterate_right k p, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), map_zero]

private theorem chartD_slice (N : ℕ) : chartD N (MvPolynomial.X 0) = 1 := by
  have hx : splitEquiv N (MvPolynomial.X 0) = Polynomial.X := by
    simp [splitEquiv, sliceChart, AlgEquiv.ofAlgHom_symm_apply, MvPolynomial.finSuccEquiv_X_zero]
  simp [chartD, hx]

private theorem chartD_coordinate (N : ℕ) :
    chartD N (sliceChart N (MvPolynomial.X 1)) = 0 := by
  simp [chartD, splitEquiv, show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    MvPolynomial.finSuccEquiv_X_succ]



end Problem
