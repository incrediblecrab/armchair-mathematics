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


theorem linePolynomial_rename {ι J : Type} (f : J → ι)
    (Q : MvPolynomial J ℝ) (e x : ι → ℝ) :
    linePolynomial (MvPolynomial.rename f Q) e x =
      linePolynomial Q (e ∘ f) (x ∘ f) := by
  classical
  unfold linePolynomial
  first
  | simpa only [MvPolynomial.eval₂_rename, Function.comp_def]
  | induction Q using MvPolynomial.induction_on <;>
      simp_all [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, Function.comp_def]

theorem hyperbolicityCone_rename {ι J : Type} (f : J → ι)
    (Q : MvPolynomial J ℝ) (e : ι → ℝ) :
    hyperbolicityCone (MvPolynomial.rename f Q) e =
      (fun x : ι → ℝ => x ∘ f) ⁻¹' hyperbolicityCone Q (e ∘ f) := by
  apply Set.ext
  intro x
  simp only [Set.mem_preimage, hyperbolicityCone, Set.mem_setOf_eq, linePolynomial_rename]

theorem isSpectrahedral_rename {ι J : Type} [Fintype ι] [Fintype J]
    (f : J → ι) (Q : MvPolynomial J ℝ) (e : ι → ℝ)
    (h : IsSpectrahedral (hyperbolicityCone Q (e ∘ f))) :
    IsSpectrahedral (hyperbolicityCone (MvPolynomial.rename f Q) e) := by
  classical
  obtain ⟨N, hN, A, hA, hK⟩ := h
  let B (i : ι) : Matrix (Fin N) (Fin N) ℝ :=
    ∑ j : J, if f j = i then A j else 0
  have hsym (i : ι) : (B i).IsSymm := by
    change (B i).transpose = B i
    apply Matrix.ext
    intro a b
    change (B i) b a = (B i) a b
    simp only [B, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : f j = i
    · simp only [if_pos hj]
      exact congrFun (congrFun (hA j) a) b
    · simp [hj]
  have hsum (x : ι → ℝ) :
      (∑ i, x i • B i) = ∑ j, x (f j) • A j := by
    simp only [B, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (f j)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  refine ⟨N, hN, B, hsym, ?_⟩
  rw [hyperbolicityCone_rename, hK]
  apply Set.ext
  intro x
  change (∑ j, (x ∘ f) j • A j).PosSemidef ↔ (∑ i, x i • B i).PosSemidef
  rw [hsum]



end Problem
