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


private theorem block_scalar_suff {b D E F s : ℝ}
    (hG : ∀ a c : ℝ, 0 ≤ D * a^2 + 2*E*a*c + F*c^2)
    (hb : 0 ≤ b) (hD : D ≤ b^2) :
    0 ≤ b*s^2 + 2*s*E + b*F := by
  rcases hb.eq_or_lt with h | h
  · subst b
    have h₀ := hG 1 0
    have hD₀ : D = 0 := by nlinarith
    have h₁ := hG (-(F+1)) (2*E)
    rw [hD₀] at h₁
    have hE : E = 0 := by nlinarith [sq_nonneg E]
    simp [hE]
  · have h₁ := hG s b
    have h₂ := mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg s)
    by_contra! hneg
    nlinarith [mul_neg_of_pos_of_neg h hneg]

private theorem block_scalar_necessity {b D : ℝ} (hD : 0 ≤ D)
    (h : ∀ s a : ℝ, 0 ≤ b*s^2 + 2*s*a*D + b*a^2*D) :
    0 ≤ b ∧ D ≤ b^2 := by
  have hb : 0 ≤ b := by simpa using h 1 0
  refine ⟨hb, ?_⟩
  rcases hb.eq_or_lt with he | hp
  · subst b
    nlinarith [h 1 (-1)]
  · by_contra! hlt
    nlinarith [h b (-1), mul_pos hp (sub_pos.mpr hlt)]

#check Matrix.PosSemidef
#check Matrix.posSemidef_iff_dotProduct_mulVec
#check Matrix.PosSemidef.dotProduct_mulVec_nonneg
#check Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
#check Matrix.fromBlocks
#check Matrix.fromBlocks_mulVec
#check Matrix.fromBlocks_transpose
#check Matrix.IsSymm.isHermitian
#check Matrix.IsHermitian.isSymm
#check Matrix.PosSemidef.submatrix
#check Matrix.PosSemidef.reindex
#check dotProduct
#check dotProduct_mulVec
#check dotProduct_sum
#check dotProduct_smul
#check smul_dotProduct
#check Sum.elim
#check Fintype.sum_sum_type
#check Fintype.equivFin
#check MvPolynomial.IsHomogeneous
#check MvPolynomial.IsHomogeneous.induction_on
#check MvPolynomial.as_sum
#check MvPolynomial.sum_monomial_eq
#check MvPolynomial.eval₂_monomial
#check MvPolynomial.monomial_add
#check Finsupp.toMultiset
#check Finsupp.card_toMultiset
#check Multiset.card_eq_two
#check Finsupp.toMultiset_injective
#check MvPolynomial.degree_eq_weight
#check MvPolynomial.degree_monomial
#check MvPolynomial.totalDegree
#check QuadraticForm.toMatrix
#check LinearMap.BilinForm.toMatrix



end Problem
