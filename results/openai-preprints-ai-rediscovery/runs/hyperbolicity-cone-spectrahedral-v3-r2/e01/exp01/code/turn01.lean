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


noncomputable def linearImage {ι κ : Type} [Fintype ι]
    (L : Matrix κ ι ℝ) (x : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, L j i * x i

noncomputable def substituteLinear {ι κ : Type} [Fintype ι]
    (L : Matrix κ ι ℝ) : MvPolynomial κ ℝ →+* MvPolynomial ι ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => ∑ i, MvPolynomial.C (L j i) * MvPolynomial.X i)

theorem linePolynomial_substituteLinear {ι κ : Type} [Fintype ι]
    (L : Matrix κ ι ℝ) (q : MvPolynomial κ ℝ) (e x : ι → ℝ) :
    linePolynomial (substituteLinear L q) e x =
      linePolynomial q (linearImage L e) (linearImage L x) := by
  classical
  let g : MvPolynomial ι ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
  let h : MvPolynomial κ ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun j => Polynomial.C (linearImage L e j) * Polynomial.X -
        Polynomial.C (linearImage L x j))
  suffices heq : g.comp (substituteLinear L) = h from DFunLike.congr_fun heq q
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [g, h, substituteLinear]
  · intro j
    simp [g, h, substituteLinear, linearImage, map_sum, map_mul, Finset.sum_mul,
      mul_sub, ← mul_assoc, Finset.sum_sub_distrib]

theorem pencil_linearImage {ι κ : Type} [Fintype ι] [Fintype κ]
    {N : ℕ} (L : Matrix κ ι ℝ) (A : κ → Matrix (Fin N) (Fin N) ℝ)
    (x : ι → ℝ) :
    (∑ i, x i • (∑ j, L j i • A j)) = ∑ j, linearImage L x j • A j := by
  classical
  simp only [linearImage, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem isSpectrahedral_linearPreimage {ι κ : Type} [Fintype ι] [Fintype κ]
    (L : Matrix κ ι ℝ) {K : Set (κ → ℝ)} (hK : IsSpectrahedral K) :
    IsSpectrahedral ((linearImage L) ⁻¹' K) := by
  classical
  obtain ⟨N, hN, A, hA, rfl⟩ := hK
  refine ⟨N, hN, fun i => ∑ j, L j i • A j, ?_, ?_⟩
  · intro i
    have htr (j : κ) : (A j).transpose = A j := hA j
    change (∑ j, L j i • A j).transpose = ∑ j, L j i • A j
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, htr]
  · ext x
    change (∑ j, linearImage L x j • A j).PosSemidef ↔
      (∑ i, x i • (∑ j, L j i • A j)).PosSemidef
    rw [pencil_linearImage]

theorem hyperbolicityCone_substituteLinear {ι κ : Type} [Fintype ι]
    (L : Matrix κ ι ℝ) (q : MvPolynomial κ ℝ) (e : ι → ℝ) :
    hyperbolicityCone (substituteLinear L q) e =
      (linearImage L) ⁻¹' hyperbolicityCone q (linearImage L e) := by
  ext x
  change (∀ t : ℂ, Polynomial.aeval t (linePolynomial (substituteLinear L q) e x) = 0 →
    t.im = 0 ∧ 0 ≤ t.re) ↔ _
  rw [linePolynomial_substituteLinear]
  rfl

theorem spectrahedral_substituteLinear {ι κ : Type} [Fintype ι] [Fintype κ]
    (L : Matrix κ ι ℝ) (q : MvPolynomial κ ℝ) (e : ι → ℝ)
    (hq : IsSpectrahedral (hyperbolicityCone q (linearImage L e))) :
    IsSpectrahedral (hyperbolicityCone (substituteLinear L q) e) := by
  rw [hyperbolicityCone_substituteLinear]
  exact isSpectrahedral_linearPreimage L hq



end Problem
