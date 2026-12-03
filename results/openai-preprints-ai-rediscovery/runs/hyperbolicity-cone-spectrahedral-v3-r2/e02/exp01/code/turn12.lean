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


open Matrix in
theorem vamos_generic_boundary_kernel {R n r : Type}
    [CommRing R] [IsDomain R] [Fintype n] [DecidableEq n] [Fintype r]
    (a b : R) (U : Matrix n n R) (D : Matrix r n R)
    (ha : a ≠ 0) (hu : U.det ≠ 0)
    (hs : (a • U - b • (D.transpose * D)).det = 0) :
    ∃ k : n → R, (a • U - b • (D.transpose * D)).mulVec k = 0 ∧
      D.mulVec k ≠ 0 := by
  obtain ⟨k, hk, hMk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  refine ⟨k, hMk, ?_⟩
  intro hD
  have hUk : U.mulVec k = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hD] at hMk
    have hz : a • U.mulVec k = 0 := by simpa using hMk
    funext j
    have hj : a * (U.mulVec k j) = 0 := congrFun hz j
    exact (mul_eq_zero.mp hj).resolve_left ha
  exact hu (Matrix.exists_mulVec_eq_zero_iff.mp ⟨k, hk, hUk⟩)

open Polynomial in
theorem vamos_weighted_line_features {ι : Type} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (g : ι → Polynomial ℝ)
    (h : Polynomial ℝ)
    (hs : ∀ s : ℝ, h ∣ ∑ i, (w i * (g i).eval s) • g i) :
    ∀ i, h ∣ g i := by
  classical
  let S := (Ideal.span ({h} : Set (Polynomial ℝ))).restrictScalars ℝ
  intro i
  apply Ideal.mem_span_singleton.mp
  change g i ∈ S
  by_contra hn
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  have hp : (∑ j, (w j * L (g j)) • g j) = (0 : Polynomial ℝ) := by
    apply Polynomial.funext
    intro s
    have hm : (∑ j, (w j * (g j).eval s) • g j) ∈ S :=
      Ideal.mem_span_singleton.mpr (hs s)
    have hz : L (∑ j, (w j * (g j).eval s) • g j) = 0 := hker hm
    simp only [map_sum, map_smul, smul_eq_mul] at hz
    change evalRingHom s (∑ j, (w j * L (g j)) • g j) = evalRingHom s 0
    simpa [Polynomial.smul_eq_C_mul, mul_assoc, mul_comm, mul_left_comm] using hz
  have hz := congrArg L hp
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hz
  have hnn (j : ι) : 0 ≤ w j * L (g j) * L (g j) := by
    rw [mul_assoc]
    exact mul_nonneg (hw j).le (mul_self_nonneg _)
  have hle := Finset.single_le_sum (f := fun j => w j * L (g j) * L (g j))
    (fun j _ => hnn j) (Finset.mem_univ i)
  rw [hz] at hle
  have hpos := mul_pos (hw i) (mul_self_pos.mpr hL)
  linarith only [hle, (mul_assoc (w i) (L (g i)) (L (g i))), hpos]



end Problem
