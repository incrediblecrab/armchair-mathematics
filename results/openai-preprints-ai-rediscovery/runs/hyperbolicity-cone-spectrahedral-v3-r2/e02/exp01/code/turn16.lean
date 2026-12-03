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


def vamosTernaryDelta (x y z : ℝ) : ℝ :=
  (x^2*(y+z) + y^2*(x+z) + z^2*(x+y) + 4*x*y*z)^2 -
    x*y*z*(x+y+z)*(z^2 + 4*(x*y+x*z+y*z))

def vamosCubic (c : Fin 10 → ℝ) (x y z : ℝ) : ℝ :=
  c 0*x^3 + c 1*y^3 + c 2*z^3 +
  c 3*x^2*y + c 4*y^2*x + c 5*x^2*z + c 6*z^2*x +
  c 7*y^2*z + c 8*z^2*y + c 9*x*y*z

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

theorem vamos_ternary_no_cubic_gram {ι : Type} [Fintype ι]
    (c : ι → Fin 10 → ℝ) :
    ¬ ∀ x y z : ℝ, ∑ i, (vamosCubic (c i) x y z)^2 = vamosTernaryDelta x y z := by
  classical
  intro H
  have point (x y z : ℝ) (h : vamosTernaryDelta x y z = 0) (i : ι) :
      vamosCubic (c i) x y z = 0 := by
    have hle := Finset.single_le_sum (f := fun j => (vamosCubic (c j) x y z)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [H, h] at hle
    nlinarith
  have zeroes (i : ι) : c i 0 = 0 ∧ c i 1 = 0 ∧ c i 2 = 0 := by
    have h₀ := point 1 0 0 (by norm_num [vamosTernaryDelta]) i
    have h₁ := point 0 1 0 (by norm_num [vamosTernaryDelta]) i
    have h₂ := point 0 0 1 (by norm_num [vamosTernaryDelta]) i
    simpa [vamosCubic] using And.intro h₀ (And.intro h₁ h₂)
  have pairs (i : ι) : c i 4 = c i 3 ∧ c i 6 = c i 5 ∧ c i 8 = c i 7 := by
    obtain ⟨h₀,h₁,h₂⟩ := zeroes i
    have h₃ := point 1 (-1) 0 (by norm_num [vamosTernaryDelta]) i
    have h₅ := point 1 0 (-1) (by norm_num [vamosTernaryDelta]) i
    have h₇ := point 0 1 (-1) (by norm_num [vamosTernaryDelta]) i
    norm_num [vamosCubic,h₀,h₁,h₂] at h₃ h₅ h₇
    exact ⟨by linarith, by linarith, by linarith⟩
  have red (i : ι) (x y z : ℝ) : vamosCubic (c i) x y z =
      x*y*(x+y)*c i 3 + x*z*(x+z)*c i 5 + y*z*(y+z)*c i 7 + x*y*z*c i 9 := by
    obtain ⟨h₀,h₁,h₂⟩ := zeroes i
    obtain ⟨h₄,h₆,h₈⟩ := pairs i
    simp only [vamosCubic,h₀,h₁,h₂,h₄,h₆,h₈]
    ring
  have tangent (j k : Fin 10) (a b : ℝ) (X Y Z : ℝ → ℝ)
      (hc : ∀ i t, vamosCubic (c i) (X t) (Y t) (Z t) =
        t*(c i j-c i k) + t^2*(c i j+c i k-c i 9))
      (hl : ∀ t, vamosTernaryDelta (X t) (Y t) (Z t) = a*t^2 + b*t^4) :
      ∑ i, (c i j-c i k)^2 = a := by
    apply vamos_extract_tangent (fun i => c i j-c i k) (fun i => c i j+c i k-c i 9) a b
    intro t
    simpa only [hc, hl] using H (X t) (Y t) (Z t)
  have h₁ := tangent 3 5 0 1 (fun _ => 1) id Neg.neg
    (by intro i t; rw [red]; dsimp; ring)
    (by intro t; unfold vamosTernaryDelta; dsimp; ring)
  have h₂ := tangent 3 7 0 1 id (fun _ => 1) Neg.neg
    (by intro i t; rw [red]; dsimp; ring)
    (by intro t; unfold vamosTernaryDelta; dsimp; ring)
  have h₃ := tangent 5 7 1 0 id Neg.neg (fun _ => 1)
    (by intro i t; rw [red]; dsimp; ring)
    (by intro t; unfold vamosTernaryDelta; dsimp; ring)
  have eqs (j k : Fin 10) (hz : ∑ i, (c i j-c i k)^2 = 0) (i : ι) : c i j = c i k := by
    have hle := Finset.single_le_sum (f := fun v => (c v j-c v k)^2)
      (fun v _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hz] at hle
    nlinarith [sq_nonneg (c i j-c i k)]
  have he (i : ι) : c i 5 = c i 7 := (eqs 3 5 h₁ i).symm.trans (eqs 3 7 h₂ i)
  simp [he] at h₃



end Problem
