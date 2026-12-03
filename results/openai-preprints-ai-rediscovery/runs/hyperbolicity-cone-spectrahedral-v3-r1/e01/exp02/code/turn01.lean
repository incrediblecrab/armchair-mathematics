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

theorem quadratic_block_form_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ u, 0 ≤ B u u)
    (x : V) (b : ℝ) :
    (∀ (s : ℝ) (y : V), 0 ≤ b * s^2 + 2 * s * B x y + b * B y y) ↔
      0 ≤ b ∧ B x x ≤ b^2 := by
  constructor
  · intro h
    have hb : 0 ≤ b := by simpa using h 1 0
    refine ⟨hb, ?_⟩
    by_cases hz : b = 0
    · have ht := h 1 (-x)
      simp [hz] at ht
      rw [hz]
      nlinarith
    · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
      have ht := h b (-x)
      simp only [map_neg, LinearMap.neg_apply, neg_neg] at ht
      by_contra! hgt
      nlinarith only [ht, mul_pos hb' (sub_pos.mpr hgt)]
  · rintro ⟨hb, hD⟩ s y
    by_cases hz : b = 0
    · have hxx : B x x = 0 := by
        rw [hz] at hD
        nlinarith [hp x]
      have hxy : B x y = 0 := by
        by_contra hn
        let t : ℝ := -(B y y + 1) / (2 * B x y)
        have ht : t * (2 * B x y) = -(B y y + 1) :=
          div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
        have htest := hp (t • x + y)
        simp [map_add, map_smul, smul_eq_mul, hs y x, hxx] at htest
        nlinarith only [htest, ht]
      simp [hz, hxy]
    · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
      have htest := hp (b • y + s • x)
      simp [map_add, map_smul, smul_eq_mul, hs y x] at htest
      by_contra! hneg
      nlinarith only [htest, mul_neg_of_pos_of_neg hb' hneg,
        mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg s)]

#check Matrix.toBilin'
#check Matrix.fromBlocks

example {ι : Type} [Fintype ι] (H : Matrix ι ι ℝ) :
    H.PosSemidef ↔ H.IsHermitian ∧ ∀ v : ι → ℝ, 0 ≤ star v ⬝ᵥ (H *ᵥ v) := by
  exact?



end Problem
