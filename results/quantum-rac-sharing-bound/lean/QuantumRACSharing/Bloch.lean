import QuantumRACSharing.Statement

/-!
# Pauli coordinates of qubit operators

`pauli z = z₁σ_x + z₂σ_y + z₃σ_z` for `z ∈ ℝ³` (indices `0, 1, 2` here). A Hermitian qubit operator is
`c 𝟙 + pauli z` with `c, z` real, and it is positive semidefinite only if `‖z‖ ≤ c`.
-/

open Matrix
open scoped ComplexOrder

namespace QuantumRAC

/-- Vectors in ℝ³. -/
abbrev V3 := Fin 3 → ℝ

/-- `z · σ = z₀ σ_x + z₁ σ_y + z₂ σ_z`. -/
def pauli (z : V3) : Op :=
  !![(z 2 : ℂ), (z 0 : ℂ) - (z 1 : ℂ) * Complex.I; (z 0 : ℂ) + (z 1 : ℂ) * Complex.I, -(z 2 : ℂ)]

/-- The scalar part of a qubit operator: `c` in `H = c 𝟙 + pauli z`. -/
noncomputable def scalarPart (H : Op) : ℝ := ((H 0 0).re + (H 1 1).re) / 2

/-- The Bloch vector of a qubit operator: `z` in `H = c 𝟙 + pauli z`. -/
noncomputable def blochVec (H : Op) : V3 := ![(H 1 0).re, (H 1 0).im, ((H 0 0).re - (H 1 1).re) / 2]

lemma pauli_add (a b : V3) : pauli (a + b) = pauli a + pauli b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring

lemma pauli_smul (r : ℝ) (a : V3) : pauli (r • a) = (r : ℂ) • pauli a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring

lemma pauli_zero : pauli 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]

/-- Pauli matrices anticommute: `(a·σ)(b·σ) + (b·σ)(a·σ) = 2 (a·b) 𝟙`. -/
lemma pauli_anticomm (a b : V3) :
    pauli a * pauli b + pauli b * pauli a = (2 * (a ⬝ᵥ b) : ℂ) • (1 : Op) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma pauli_conjTranspose (a : V3) : (pauli a)ᴴ = pauli a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.conjTranspose_apply] <;> ring

lemma trace_pauli (a : V3) : (pauli a).trace = 0 := by
  simp [pauli, Matrix.trace, Fin.sum_univ_two]

/-- A Hermitian qubit operator is `c 𝟙 + pauli z` with `c` and `z` real. -/
lemma hermitian_decomp {H : Op} (hH : H.IsHermitian) :
    H = (scalarPart H : ℂ) • (1 : Op) + pauli (blochVec H) := by
  have h01 : H 0 1 = star (H 1 0) := by
    have := congrFun (congrFun hH 0) 1
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h00 : (H 0 0).im = 0 := by
    have := congrFun (congrFun hH 0) 0
    simp [Matrix.conjTranspose_apply] at this
    have := congrArg Complex.im this
    simp at this
    linarith
  have h11 : (H 1 1).im = 0 := by
    have := congrFun (congrFun hH 1) 1
    simp [Matrix.conjTranspose_apply] at this
    have := congrArg Complex.im this
    simp at this
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [scalarPart, blochVec, pauli, h01, h00, h11, Matrix.one_apply] <;> ring

/-- If `c 𝟙 + pauli z ⪰ 0` then `z · z ≤ c²` and `0 ≤ c`. -/
lemma psd_bloch {c : ℝ} {z : V3} (h : ((c : ℂ) • (1 : Op) + pauli z).PosSemidef) :
    0 ≤ c ∧ z ⬝ᵥ z ≤ c ^ 2 := by
  have d0 := (Complex.le_def.mp (h.diag_nonneg (i := 0))).1
  have d1 := (Complex.le_def.mp (h.diag_nonneg (i := 1))).1
  have hd := (Complex.le_def.mp h.det_nonneg).1
  rw [Matrix.det_fin_two] at hd
  simp [pauli, Matrix.one_apply] at d0 d1 hd
  refine ⟨by linarith, ?_⟩
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith

end QuantumRAC
