import Mathlib

namespace Problem

noncomputable def linePolynomial {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) p

def IsHyperbolic {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  (∃ d : ℕ, p.IsHomogeneous d) ∧ MvPolynomial.eval e p ≠ 0 ∧
    ∀ (x : ι → ℝ) (t : ℂ), Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0

def hyperbolicityCone {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0 ∧ 0 ≤ t.re}

def IsSpectrahedral {ι : Type} [Fintype ι] (K : Set (ι → ℝ)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ A : ι → Matrix (Fin N) (Fin N) ℝ, (∀ i, (A i).IsSymm) ∧
    K = {x : ι → ℝ | (∑ i, x i • A i).PosSemidef}

def P : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ),
    IsHyperbolic p e → IsSpectrahedral (hyperbolicityCone p e)


-- If a linear functional kills every slice of a polynomial Gram kernel,
-- it kills each feature. This lets us test divisibility of the features
-- by applying coefficient functionals to polynomial remainders.
theorem vamos_gram_annihilator {ι : Type} [Fintype ι]
    (g : ι → Polynomial ℝ) (L : Polynomial ℝ →ₗ[ℝ] ℝ)
    (h : ∀ s : ℝ, L (∑ i, (g i).eval s • g i) = 0) :
    ∀ i, L (g i) = 0 := by
  classical
  have hp : (∑ i, L (g i) • g i) = (0 : Polynomial ℝ) := by
    apply Polynomial.funext
    intro x
    simpa [Polynomial.eval_finset_sum, smul_eq_mul, mul_comm] using h x
  have hs := congrArg L hp
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hs
  intro i
  have hle : L (g i) * L (g i) ≤ ∑ j, L (g j) * L (g j) :=
    Finset.single_le_sum (f := fun j => L (g j) * L (g j))
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [hs] at hle
  nlinarith [sq_nonneg (L (g i))]

#check Polynomial.modByMonicHom
#check Polynomial.modByMonic_eq_zero_iff_dvd
#check Polynomial.lcoeff



end Problem
