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


theorem vamos_gram_annihilator {σ ι : Type} [Fintype ι]
    (g : ι → MvPolynomial σ ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (h : ∀ x : σ → ℝ, L (∑ i, MvPolynomial.eval x (g i) • g i) = 0) :
    ∀ i, L (g i) = 0 := by
  classical
  have hp : (∑ i, L (g i) • g i) = (0 : MvPolynomial σ ℝ) := by
    apply MvPolynomial.funext
    intro x
    simpa [map_sum, MvPolynomial.smul_eq_C_mul, mul_comm] using h x
  have hs := congrArg L hp
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hs
  intro i
  have hle : L (g i) * L (g i) ≤ ∑ j, L (g j) * L (g j) :=
    Finset.single_le_sum (f := fun j => L (g j) * L (g j))
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [hs] at hle
  nlinarith [sq_nonneg (L (g i))]

#check Submodule.exists_le_ker_of_notMem
#check Submodule.exists_le_ker_of_not_mem
#check SeparatingDual.exists_ne_zero
#check Submodule.mkQ
#check Ideal.mem_span_singleton
#check MvPolynomial.eval_smul



end Problem
