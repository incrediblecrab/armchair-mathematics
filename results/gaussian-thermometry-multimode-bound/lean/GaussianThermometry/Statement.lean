import Mathlib

/-!
# The N′-mode bound of arXiv:2610.02625v1, stated from the paper's definitions

Supplemental Material, Sec. S6, "Framework for the N-mode bound" (PDF page 19):
"Let N′ count the modes together with any vacuum ancillas, let L ⊂ ℝ^{2N′} be the Lagrangian
subspace of the N′ commuting quadratures that the homodynes record, and let A hold an orthonormal
basis of L in its rows, so that the records are y = Ax with covariance C = AVAᵀ and response
∂C = ADAᵀ, D = ⊕ᵢ μᵢ I₂. [...] the Fisher information ½ Tr[(C⁻¹∂C)²]".

Eq. (S19) (page 15): "Θ²F_i^loc = μᵢ²/Γ(νᵢ), Γ(ν) = min{2ν², (ν+1)²}", and page 20:
"The universal bound for N′ modes is [...] F ≤ (4 − 2√2) F_local^max", where
F_local^max = Σᵢ F_i^loc. Proposition 1 takes "any widths ν₁, ν₂ ≥ 1 and any responses".

Coordinates of ℝ^{2N′} are indexed by `Fin 2 × Fin n`: `(0, i)` is the position quadrature qᵢ
of mode `i` and `(1, i)` its momentum pᵢ. This is a fixed relabelling of the paper's ordering
(q₁, p₁, q₂, p₂, …), applied to V, D, Ω and A alike, so it changes nothing.
-/

open Matrix

namespace GaussianThermometry

/-- Γ(ν) = min{2ν², (ν + 1)²}, Eq. (S19) of arXiv:2610.02625v1. -/
noncomputable def Γ (ν : ℝ) : ℝ := min (2 * ν ^ 2) ((ν + 1) ^ 2)

/-- The 2 × 2 symplectic block of one mode. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The symplectic form Ω = ⊕ᵢ J on ℝ^{2N′}. A subspace L is isotropic when uᵀΩv = 0 for all
u, v ∈ L ("the Lagrangian condition uᵀΩv = 0 on L", page 19). -/
def Ω (n : ℕ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ := blockDiagonal fun _ => J

/-- ⊕ᵢ xᵢ I₂: the covariance V = ⊕ᵢ νᵢ I₂ of the input modes and its response D = ⊕ᵢ μᵢ I₂. -/
def blockScalar {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ :=
  blockDiagonal fun i => x i • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- The Fisher information F = ½ Tr[(C⁻¹∂C)²] of the records y = Ax, with C = AVAᵀ and
∂C = ADAᵀ. -/
noncomputable def fisher {n : ℕ} (A : Matrix (Fin n) (Fin 2 × Fin n) ℝ) (ν μ : Fin n → ℝ) : ℝ :=
  (1 / 2) * trace (((A * blockScalar ν * Aᵀ)⁻¹ * (A * blockScalar μ * Aᵀ)) ^ 2)

/-- The N′-mode bound that the paper leaves open for N′ ≥ 4 (it proves N′ = 2 and N′ = 3): for
every N′ ≥ 4, all widths νᵢ ≥ 1, all real responses μᵢ, and every Lagrangian subspace L, given
by a matrix A whose N′ rows are an orthonormal basis of L (A Aᵀ = 1, and A Ω Aᵀ = 0, so the
N′-dimensional span of the rows is isotropic, hence Lagrangian), F ≤ (4 − 2√2) Σᵢ μᵢ²/Γ(νᵢ). -/
def MultimodeBound : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ ν μ : Fin n → ℝ, (∀ i, 1 ≤ ν i) →
    ∀ A : Matrix (Fin n) (Fin 2 × Fin n) ℝ, A * Aᵀ = 1 → A * Ω n * Aᵀ = 0 →
      fisher A ν μ ≤ (4 - 2 * Real.sqrt 2) * ∑ i, μ i ^ 2 / Γ (ν i)

end GaussianThermometry
