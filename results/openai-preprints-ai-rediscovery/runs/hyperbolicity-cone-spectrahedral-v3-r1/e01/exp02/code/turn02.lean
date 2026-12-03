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


open Matrix
open scoped Matrix

noncomputable def quadraticBlock {ι : Type} [Fintype ι]
    (H : Matrix ι ι ℝ) (x : ι → ℝ) (b : ℝ) :
    Matrix (Option ι) (Option ι) ℝ := fun i j =>
  match i, j with
  | none, none => b
  | none, some k => (H *ᵥ x) k
  | some k, none => (H *ᵥ x) k
  | some k, some l => b * H k l

theorem quadraticBlock_hermitian {ι : Type} [Fintype ι]
    (H : Matrix ι ι ℝ) (h : H.IsHermitian) (x : ι → ℝ) (b : ℝ) :
    (quadraticBlock H x b).IsHermitian := by
  have he (i j : ι) : H j i = H i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h i) j
  change (quadraticBlock H x b)ᴴ = quadraticBlock H x b
  ext i j
  cases i <;> cases j <;> simp [Matrix.conjTranspose_apply, quadraticBlock, he]

theorem quadraticBlock_dot {ι : Type} [Fintype ι]
    (H : Matrix ι ι ℝ) (x : ι → ℝ) (b : ℝ) (v : Option ι → ℝ) :
    v ⬝ᵥ (quadraticBlock H x b *ᵥ v) =
      b * (v none)^2 + 2 * v none * ((fun i => v (some i)) ⬝ᵥ (H *ᵥ x)) +
        b * ((fun i => v (some i)) ⬝ᵥ (H *ᵥ fun i => v (some i))) := by
  classical
  let y : ι → ℝ := fun i => v (some i)
  have row0 : (quadraticBlock H x b *ᵥ v) none =
      b * v none + y ⬝ᵥ (H *ᵥ x) := by
    simp [mulVec, dotProduct, Fintype.sum_option, quadraticBlock, y, mul_comm]
  have rowi (i : ι) : (quadraticBlock H x b *ᵥ v) (some i) =
      (H *ᵥ x) i * v none + b * (H *ᵥ y) i := by
    simp [mulVec, dotProduct, Fintype.sum_option, quadraticBlock, y,
      Finset.mul_sum, mul_assoc]
  have term (i : ι) : v (some i) * (quadraticBlock H x b *ᵥ v) (some i) =
      v none * (y i * (H *ᵥ x) i) + b * (y i * (H *ᵥ y) i) := by
    rw [rowi]
    dsimp [y]
    ring
  change (∑ k, v k * (quadraticBlock H x b *ᵥ v) k) =
    b * (v none)^2 + 2 * v none * (y ⬝ᵥ (H *ᵥ x)) + b * (y ⬝ᵥ (H *ᵥ y))
  rw [Fintype.sum_option]
  simp only [row0, term, Finset.sum_add_distrib, ← Finset.mul_sum]
  change v none * (b * v none + y ⬝ᵥ (H *ᵥ x)) +
    (v none * (y ⬝ᵥ (H *ᵥ x)) + b * (y ⬝ᵥ (H *ᵥ y))) = _
  ring

theorem quadratic_toBilin_dot {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (v w : ι → ℝ) :
    H.toBilin' v w = v ⬝ᵥ (H *ᵥ w) := by
  exact?

theorem quadratic_toBilin_symm {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (h : H.IsHermitian) (v w : ι → ℝ) :
    H.toBilin' v w = H.toBilin' w v := by
  have he (i j : ι) : H j i = H i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h i) j
  simp only [quadratic_toBilin_dot, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [he i j]
  ring

#check Matrix.PosSemidef.submatrix
#check quadratic_block_form_iff



end Problem
