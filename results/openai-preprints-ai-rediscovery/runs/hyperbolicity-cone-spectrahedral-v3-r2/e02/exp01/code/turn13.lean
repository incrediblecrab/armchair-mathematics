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


open Polynomial in
theorem vamos_rank_one_line_divisibility {ι : Type} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (a b h : Polynomial ℝ) (g : ι → Polynomial ℝ)
    (H : ∀ s : ℝ,
      (b * C (a.eval s) - a * C (b.eval s)) * h * C (h.eval s) =
        (X - C s) * (∑ i, (w i * (g i).eval s) • g i)) :
    ∀ i, h ∣ g i := by
  classical
  let S := (Ideal.span ({h} : Set (Polynomial ℝ))).restrictScalars ℝ
  have hs (s : ℝ) : (∑ i, (w i * (g i).eval s) • g i) ∈ S := by
    apply Ideal.mem_span_singleton.mpr
    have hd : X - C s ∣ b * C (a.eval s) - a * C (b.eval s) := by
      apply Polynomial.dvd_iff_isRoot.mpr
      simp [Polynomial.IsRoot, mul_comm]
    obtain ⟨q, hq⟩ := hd
    refine ⟨q * C (h.eval s), mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero s) ?_⟩
    rw [← H s, hq]
    ring
  intro i
  apply Ideal.mem_span_singleton.mp
  change g i ∈ S
  by_contra hn
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  have hp : (∑ j, (w j * L (g j)) • g j) = (0 : Polynomial ℝ) := by
    apply Polynomial.funext
    intro s
    have hz : L (∑ j, (w j * (g j).eval s) • g j) = 0 := hker (hs s)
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
