import QuantumRACSharing.Statement

/-!
# The bound is attained at n = 4 (a check on the conventions of `Statement`)

Alice sends the majority symbol as a computational-basis state (ties to the first symbol), the
channel copies it in the computational basis (`J = |000⟩⟨000| + |111⟩⟨111|`), and both receivers
measure in the computational basis for every query. Both values equal `S_C(4, 2) = 11/16`.
-/

open Matrix
open scoped ComplexOrder

namespace QuantumRAC

/-- `|k⟩⟨k|`. -/
def proj (k : Fin 2) : Op := Matrix.diagonal (fun i => if i = k then 1 else 0)

/-- The Choi matrix `|000⟩⟨000| + |111⟩⟨111|` of the classical copy channel. -/
def copyChoi : Op3 := Matrix.diagonal (fun p => if p.2.1 = p.1 ∧ p.2.2 = p.1 then 1 else 0)

/-- The majority symbol of a string of length 4, ties to symbol `0`. -/
def majority4 (x : Fin 4 → Fin 2) : Fin 2 :=
  if 2 ≤ (Finset.univ.filter (fun y => x y = 0)).card then 0 else 1

lemma proj_posSemidef (k : Fin 2) : (proj k).PosSemidef :=
  PosSemidef.diagonal (d := fun i => if i = k then (1 : ℂ) else 0)
    (fun i => by by_cases h : i = k <;> simp [h])

lemma proj_isState (k : Fin 2) : IsState (proj k) := by
  refine ⟨proj_posSemidef k, ?_⟩
  fin_cases k <;> simp [proj, Matrix.trace, Fin.sum_univ_two]

lemma proj_isMeasurement : IsMeasurement proj := by
  refine ⟨proj_posSemidef, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj, Matrix.one_apply]

lemma copyChoi_isChannel : IsChannel copyChoi := by
  refine ⟨PosSemidef.diagonal
    (d := fun p : Fin 2 × (Fin 2 × Fin 2) => if p.2.1 = p.1 ∧ p.2.2 = p.1 then (1 : ℂ) else 0)
    (fun p => by dsimp only; split_ifs <;> simp), ?_⟩
  intro a a'
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> fin_cases a' <;> simp [copyChoi, Matrix.diagonal_apply]

lemma traceOutB2_copy (k : Fin 2) : traceOutB2 (channel copyChoi (proj k)) = proj k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [traceOutB2, channel, copyChoi, proj, Fin.sum_univ_two, Matrix.diagonal_apply]

lemma traceOutB1_copy (k : Fin 2) : traceOutB1 (channel copyChoi (proj k)) = proj k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [traceOutB1, channel, copyChoi, proj, Fin.sum_univ_two, Matrix.diagonal_apply]

lemma trace_proj_mul (k b : Fin 2) : (proj k * proj b).trace.re = if k = b then 1 else 0 := by
  fin_cases k <;> fin_cases b <;> simp [proj, Matrix.trace, Fin.sum_univ_two]

lemma majority4_count :
    (∑ x : Fin 4 → Fin 2, ∑ y : Fin 4, if majority4 x = x y then (1 : ℕ) else 0) = 44 := by
  decide +kernel

lemma majority4_sum :
    (∑ x : Fin 4 → Fin 2, ∑ y : Fin 4, if majority4 x = x y then (1 : ℝ) else 0) = 44 := by
  have := majority4_count
  exact_mod_cast this

theorem classicalValue_four : classicalValue 4 = 11 / 16 := by
  norm_num [classicalValue, Nat.choose]

/-- Bob₁'s value for the majority-and-copy strategy at `n = 4` is `S_C(4, 2) = 11/16`. -/
theorem S₁_majority4 :
    S₁ 4 (fun x => proj (majority4 x)) copyChoi (fun _ => proj) = classicalValue 4 := by
  rw [classicalValue_four]
  simp only [S₁, successProb, traceOutB2_copy, trace_proj_mul, majority4_sum]
  norm_num

/-- Bob₂'s value for the same strategy is also `S_C(4, 2)`. -/
theorem S₂_majority4 :
    S₂ 4 (fun x => proj (majority4 x)) copyChoi (fun _ => proj) = classicalValue 4 := by
  rw [classicalValue_four]
  simp only [S₂, successProb, traceOutB1_copy, trace_proj_mul, majority4_sum]
  norm_num

/-- The strategy is admissible, so the bound of `SharingBound` is attained at `n = 4`. -/
theorem sharp_four :
    (∀ x, IsState (proj (majority4 x))) ∧ IsChannel copyChoi ∧ (∀ _ : Fin 4, IsMeasurement proj) ∧
    (S₁ 4 (fun x => proj (majority4 x)) copyChoi (fun _ => proj) +
      S₂ 4 (fun x => proj (majority4 x)) copyChoi (fun _ => proj)) / 2 = classicalValue 4 := by
  refine ⟨fun x => proj_isState _, copyChoi_isChannel, fun _ => proj_isMeasurement, ?_⟩
  rw [S₁_majority4, S₂_majority4]
  ring

/-! ### A non-diagonal check: appending `|0⟩⟨0|`

The channel `ρ ↦ ρ ⊗ |0⟩⟨0|` has Choi matrix `|Ω⟩⟨Ω|` with `|Ω⟩ = Σ_a |a⟩|a⟩|0⟩`. It is admissible,
Bob₁ receives exactly `ρ` (not its transpose) for every qubit operator `ρ`, and Bob₂ receives
`Tr ρ · |0⟩⟨0|`. -/

/-- `⟨Ω|` as a row: `Ω (a, (b, c)) = [b = a ∧ c = 0]`. -/
def omegaRow : Matrix (Fin 1) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  fun _ p => if p.2.1 = p.1 ∧ p.2.2 = 0 then 1 else 0

/-- The Choi matrix of `ρ ↦ ρ ⊗ |0⟩⟨0|`. -/
def appendChoi : Op3 := omegaRowᴴ * omegaRow

lemma appendChoi_isChannel : IsChannel appendChoi := by
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self omegaRow, ?_⟩
  intro a a'
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> fin_cases a' <;>
    simp [appendChoi, omegaRow, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem traceOutB2_append (ρ : Op) : traceOutB2 (channel appendChoi ρ) = ρ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceOutB2, channel, appendChoi, omegaRow, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem traceOutB1_append (ρ : Op) : traceOutB1 (channel appendChoi ρ) = ρ.trace • proj 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceOutB1, channel, appendChoi, omegaRow, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.trace, proj]

end QuantumRAC
