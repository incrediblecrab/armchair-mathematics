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


open scoped ComplexConjugate

def UpperStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.aeval z p ≠ 0

theorem aeval_linePolynomial_complex {ι : Type} (p : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e x) =
      MvPolynomial.aeval (fun i => (e i : ℂ) * t - (x i : ℂ)) p := by
  let f : MvPolynomial ι ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
  let g : MvPolynomial ι ℝ →ₐ[ℝ] ℂ :=
    MvPolynomial.aeval (fun i => (e i : ℂ) * t - (x i : ℂ))
  suffices hh : (Polynomial.aeval t : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom.comp f =
      g.toRingHom from DFunLike.congr_fun hh p
  apply MvPolynomial.ringHom_ext <;> intro i <;> simp [f, g]

theorem realPolynomial_aeval_conj (p : Polynomial ℝ) (t : ℂ) :
    Polynomial.aeval (conj t) p = conj (Polynomial.aeval t p) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp

theorem upperStable_iff_lineRoots {ι : Type} (p : MvPolynomial ι ℝ) :
    UpperStable p ↔ ∀ (e x : ι → ℝ), (∀ i, 0 < e i) →
      ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0 := by
  constructor
  · intro hs e x he
    have hnon (t : ℂ) (ht : 0 < t.im) :
        Polynomial.aeval t (linePolynomial p e x) ≠ 0 := by
      rw [aeval_linePolynomial_complex]
      apply hs
      intro i
      simpa [Complex.sub_im, Complex.mul_im] using (mul_pos (he i) ht)
    intro t hroot
    rcases lt_trichotomy t.im 0 with hneg | hzero | hpos
    · exfalso
      apply hnon (conj t) (by simpa using hneg)
      rw [realPolynomial_aeval_conj, hroot, map_zero]
    · exact hzero
    · exact (hnon t hpos hroot).elim
  · intro h z hz hzroot
    let e : ι → ℝ := fun i => (z i).im
    let x : ι → ℝ := fun i => -(z i).re
    have hcoord (i : ι) : (e i : ℂ) * Complex.I - (x i : ℂ) = z i := by
      apply Complex.ext <;> simp [e, x, Complex.mul_re, Complex.mul_im]
    have hh := h e x hz Complex.I (by
      rw [aeval_linePolynomial_complex]
      simpa only [hcoord] using hzroot)
    simpa using hh

#check MvPolynomial.IsHomogeneous.eval₂_smul
#check MvPolynomial.IsHomogeneous.eval_smul
#check MvPolynomial.IsHomogeneous.aeval_smul



end Problem
