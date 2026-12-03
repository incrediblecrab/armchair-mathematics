import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open MvPolynomial in
theorem coordinate_of_affine_graph {n : ℕ} {σ : Type*}
    (i : Fin n) (j : σ → Fin n) (hj : ∀ l, j l ≠ i)
    (p : MvPolynomial σ ℂ) (c : ℂ) (hc : c ≠ 0) :
    IsCoordinate n (C c * X i + rename j p) := by
  classical
  let A := MvPolynomial (Fin n) ℂ
  let H : A := rename j p
  let f : A →ₐ[ℂ] A := aeval (fun l => if l = i then C c * X i + H else X l)
  let g : A →ₐ[ℂ] A := aeval (fun l => if l = i then C c⁻¹ * (X i - H) else X l)
  have hf (l : Fin n) : f (X l) = if l = i then C c * X i + H else X l := by
    simp [f]
  have hg (l : Fin n) : g (X l) = if l = i then C c⁻¹ * (X i - H) else X l := by
    simp [g]
  have fixH (e : A →ₐ[ℂ] A) (he : ∀ l, l ≠ i → e (X l) = X l) : e H = H := by
    have hh : e.comp (rename j) = (rename j : MvPolynomial σ ℂ →ₐ[ℂ] A) := by
      apply MvPolynomial.algHom_ext
      intro l
      simpa using he (j l) (hj l)
    exact DFunLike.congr_fun hh p
  have hfH := fixH f (fun l hl => by simp [hf, hl])
  have hgH := fixH g (fun l hl => by simp [hg, hl])
  have hfC (r : ℂ) : f (C r) = C r := f.commutes r
  have hgC (r : ℂ) : g (C r) = C r := g.commutes r
  have hc₁ : C c⁻¹ * C c = (1 : A) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hc₂ : C c * C c⁻¹ = (1 : A) := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hfg : f.comp g = AlgHom.id ℂ A := by
    apply MvPolynomial.algHom_ext
    intro l
    by_cases hl : l = i
    · subst l
      simp [hf, hg, hfC, hfH, ← mul_assoc, hc₁]
    · simp [hf, hg, hl]
  have hgf : g.comp f = AlgHom.id ℂ A := by
    apply MvPolynomial.algHom_ext
    intro l
    by_cases hl : l = i
    · subst l
      simp [hf, hg, hgC, hgH, ← mul_assoc, hc₂]
    · simp [hf, hg, hl]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, i, ?_⟩
  change f (X i) = _
  simpa [H] using hf i

#check associated_of_dvd_dvd
#check MvPolynomial.isUnit_iff
#check MvPolynomial.isUnit_iff_totalDegree_of_isReduced
#check MvPolynomial.aeval_unique
#check Ideal.mem_span_singleton



end Problem
