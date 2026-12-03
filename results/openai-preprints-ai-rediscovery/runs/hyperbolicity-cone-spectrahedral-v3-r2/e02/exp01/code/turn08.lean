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


theorem vamos_open_gram_mem {σ ι : Type} [Fintype ι]
    (a : MvPolynomial σ ℝ) (ha : a ≠ 0) (g : ι → MvPolynomial σ ℝ)
    (S : Submodule ℝ (MvPolynomial σ ℝ))
    (h : ∀ x : σ → ℝ, MvPolynomial.eval x a ≠ 0 →
      (∑ i, MvPolynomial.eval x (g i) • g i) ∈ S) :
    ∀ i, g i ∈ S := by
  classical
  intro i
  by_contra hn
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let q : MvPolynomial σ ℝ := ∑ j, L (g j) • g j
  have he (x : σ → ℝ) :
      MvPolynomial.eval x q = L (∑ j, MvPolynomial.eval x (g j) • g j) := by
    simp only [map_sum, map_smul, smul_eq_mul]
    simp [q, MvPolynomial.smul_eq_C_mul, mul_comm]
  have haz : a * q = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero, he]
    by_cases hz : MvPolynomial.eval x a = 0
    · simp [hz]
    · have hzero : L (∑ j, MvPolynomial.eval x (g j) • g j) = 0 := hker (h x hz)
      simp [hzero]
  have hq : q = 0 := (mul_eq_zero.mp haz).resolve_left ha
  have hs := congrArg L hq
  simp only [q, map_sum, map_smul, smul_eq_mul, map_zero] at hs
  have hle : L (g i) * L (g i) ≤ ∑ j, L (g j) * L (g j) :=
    Finset.single_le_sum (f := fun j => L (g j) * L (g j))
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [hs] at hle
  exact hL (by nlinarith [sq_nonneg (L (g i))])

#check IsRelPrime.dvd_of_dvd_mul_left
#check IsRelPrime.dvd_of_dvd_mul_right
#check IsRelPrime.dvd_of_dvd_mul_left_of_dvd
#check Matrix.dotProduct_mulVec
#check Matrix.vecMul_transpose
#check Matrix.mulVec_mulVec



end Problem
