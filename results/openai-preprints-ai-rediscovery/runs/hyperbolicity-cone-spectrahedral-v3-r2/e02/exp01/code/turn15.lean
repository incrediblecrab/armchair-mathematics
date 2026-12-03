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


open Polynomial MvPolynomial in
theorem vamos_lift_parallel_divisibility {σ : Type}
    (h g : Polynomial (MvPolynomial σ ℝ)) (hm : h.Monic)
    (hs : ∀ y : σ → ℝ, h.map (MvPolynomial.eval y) ∣ g.map (MvPolynomial.eval y)) :
    h ∣ g := by
  apply (Polynomial.modByMonic_eq_zero_iff_dvd hm).mp
  apply Polynomial.ext
  intro n
  apply MvPolynomial.funext
  intro y
  let E := MvPolynomial.eval y
  have hc : (g %ₘ h).map E = g.map E %ₘ h.map E := by exact?
  have hz : g.map E %ₘ h.map E = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (hm.map E)).mpr (hs y)
  have he := congrArg (fun q : Polynomial ℝ => q.coeff n) (hc.trans hz)
  simpa [Polynomial.coeff_map, E] using he

-- Delta_78 / 4 after identifying x1=x2=x, x3=x4=y, x5=x6=z.
def vamosTernaryDelta (x y z : ℝ) : ℝ :=
  (x^2*(y+z) + y^2*(x+z) + z^2*(x+y) + 4*x*y*z)^2 -
    x*y*z*(x+y+z)*(z^2 + 4*(x*y+x*z+y*z))

theorem vamos_ternary_lines (t : ℝ) :
    vamosTernaryDelta 1 t (-t) = t^4 ∧
    vamosTernaryDelta t 1 (-t) = t^4 ∧
    vamosTernaryDelta t (-t) 1 = t^2 := by
  unfold vamosTernaryDelta
  constructor
  · ring
  constructor <;> ring

-- A cubic Gram feature on those lines reduces to t*d+t²*q once
-- its constant and cubic terms vanish. Extract the squared tangent norm.
theorem vamos_extract_tangent {ι : Type} [Fintype ι]
    (d q : ι → ℝ) (c e : ℝ)
    (h : ∀ t : ℝ, ∑ i, (t * d i + t^2 * q i)^2 = c*t^2 + e*t^4) :
    ∑ i, (d i)^2 = c := by
  have H (i : ι) : 12 * (d i)^2 =
      12 * (1 * d i + (1:ℝ)^2 * q i)^2 +
      4 * ((-1) * d i + (-1:ℝ)^2 * q i)^2 -
      (2 * d i + (2:ℝ)^2 * q i)^2 := by ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => H i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h] at hs
  linarith



end Problem
