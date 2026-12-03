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
  ext n
  apply MvPolynomial.funext
  intro y
  let E := MvPolynomial.eval y
  have hc : (g %ₘ h).map E = g.map E %ₘ h.map E := by exact?
  have hz : g.map E %ₘ h.map E = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (hm.map E)).mpr (hs y)
  have he := congrArg (fun q : Polynomial ℝ => q.coeff n) (hc.trans hz)
  simpa [Polynomial.coeff_map, E] using he

#check MvPolynomial.optionEquivLeft
#check Polynomial.natDegree_le_of_degree_le
#check Polynomial.natDegree_mul
#check Polynomial.natDegree_sum_le



end Problem
