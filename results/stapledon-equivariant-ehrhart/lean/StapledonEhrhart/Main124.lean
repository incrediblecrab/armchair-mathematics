import StapledonEhrhart.FreeSumCount

/-!
# The refutation of Conjecture 12.4 in the fixed-interior-point case

The witness: n = 14 and w = (6, 1, …, 1) ∈ ℕ¹⁴ (with the eliminated weight 1, the weight vector is
(6, 1¹⁴) ∈ ℕ¹⁵, W = 20). P = E ⊕ Q has dimension 3 + 14 = 17 in M′ = ℤ¹⁸.

* `HQ_wW`: h*_Q = 1 + t + t² + 2t³ + t⁴ + 2t⁵ + t⁶ + 2t⁷ + t⁸ + t⁹ + 2t¹⁰ + t¹¹ + 2t¹² + t¹³ + t¹⁴
  = (1 + t) · B(t).
* `phi_eq`: φ[t](1) and φ[t](σ) are explicit polynomials of degree 17.
* φ₁₀(1) = h*₁₀ = 14 and φ₁₀(σ) = −14, so φ₁₀ is 14 copies of the sign character and the trivial
  representation does not occur in it: ⟨φ₁₀, 1⟩ = (14 − 14)/2 = 0.
-/

namespace Stapledon124

open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries phi IsSetup)
open Stapledon122 (gs FinFib I I_mul gs_prod gs_nat gs_pi gs_fintype finFib_prod finFib_nat finFib_pi
  finFib_fintype Param charpolyRev_fromBlocks_diag charpolyRev_one)
open Stapledon122 (IsCharacter)
open Finset Matrix PowerSeries

/-- The weights (6, 1, …, 1) of the 14 basis vertices of Q. -/
def wW : Fin 14 → ℕ := fun j => if j = 0 then 6 else 1

theorem Wt_wW : Wt wW = 20 := by decide +kernel

/-- htk k for k < 20. -/
def tblQ : Fin 20 → ℕ := ![0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 7, 8, 9, 10, 10, 11, 12, 12, 13, 14]

theorem htk_wW : ∀ k : Fin 20, htk wW k = tblQ k := by decide +kernel

/-- h*_Q / (1 + t). -/
noncomputable def BQ : PowerSeries ℤ :=
  1 + X ^ 2 + X ^ 3 + 2 * X ^ 5 - X ^ 6 + 3 * X ^ 7 - 2 * X ^ 8 + 3 * X ^ 9 - X ^ 10 +
    2 * X ^ 11 + X ^ 13

theorem HQ_wW : HQ wW = (1 + X) * BQ := by
  unfold HQ
  rw [Fin.sum_univ_eq_sum_range (fun k => (X : PowerSeries ℤ) ^ htk wW k), Wt_wW,
    ← Fin.sum_univ_eq_sum_range (fun k => (X : PowerSeries ℤ) ^ htk wW k) 20]
  simp only [htk_wW]
  simp [Fin.sum_univ_succ, tblQ, BQ]
  ring

/-- Coefficients of φ[t](1) (`true`) and φ[t](σ) (`false`). -/
def tab : Bool → Fin 18 → ℤ
  | true => ![1, 6, 11, 13, 17, 18, 18, 18, 18, 17, 14, 17, 18, 18, 17, 12, 6, 1]
  | false => ![1, 0, 7, 1, 7, 8, 0, 16, -8, 23, -14, 23, -8, 16, -1, 8, 0, 1]

noncomputable def tabPoly (b : Bool) : PowerSeries ℤ :=
  ∑ k : Fin 18, PowerSeries.C (tab b k) * X ^ (k : ℕ)

theorem phiSeries_one : phiSeries (ρW 14) (VW wW) 1 = tabPoly true := by
  rw [phi_one, HQ_wW]
  norm_num [tabPoly, tab, BQ, Fin.sum_univ_succ, map_ofNat]
  ring

theorem one_add_X_ne_zero : (1 + X : PowerSeries ℤ) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 0) h
  simp at this

theorem phiSeries_σ : phiSeries (ρW 14) (VW wW) σ = tabPoly false := by
  apply mul_left_cancel₀ one_add_X_ne_zero
  rw [phi_σ, HQ_wW]
  norm_num [tabPoly, tab, BQ, Fin.sum_univ_succ, map_ofNat]
  ring

theorem phiSeries_eq (g : C2) : phiSeries (ρW 14) (VW wW) g = tabPoly (decide (g = 1)) := by
  rcases C2_cases g with rfl | rfl
  · exact phiSeries_one
  · rw [phiSeries_σ]
    simp [σ_ne_one]

theorem phi_eq (i : ℕ) (g : C2) :
    phi (ρW 14) (VW wW) i g = if h : i < 18 then tab (decide (g = 1)) ⟨i, h⟩ else 0 := by
  have coeffMono (a : ℤ) (k : ℕ) :
      PowerSeries.coeff i (PowerSeries.C a * PowerSeries.X ^ k) = if k = i then a else 0 := by
    first
    | rw [PowerSeries.coeff_C_mul_X_pow]
    | rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    all_goals
      by_cases h : k = i
      · subst k; simp
      · simp [h, Ne.symm h]
  rw [phi, phiSeries_eq, tabPoly, map_sum]
  by_cases hi : i < 18
  · rw [dif_pos hi]
    let j : Fin 18 := ⟨i, hi⟩
    calc
      _ = PowerSeries.coeff i (PowerSeries.C (tab (decide (g = 1)) j) * PowerSeries.X ^ (j : ℕ)) := by
        apply Finset.sum_eq_single j
        · intro k _ hk
          have hn : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
          rw [coeffMono, if_neg hn]
        · simp
      _ = _ := by rw [coeffMono, if_pos (show (j : ℕ) = i from rfl)]
  · rw [dif_neg hi]
    apply Finset.sum_eq_zero
    intro k _
    have hn : (k : ℕ) ≠ i := fun h => hi (h ▸ k.isLt)
    rw [coeffMono, if_neg hn]

theorem sum_C2 (f : C2 → ℚ) : ∑ g, f g = f 1 + f σ := by
  rw [show (Finset.univ : Finset C2) = {1, σ} by decide,
    Finset.sum_pair (Ne.symm σ_ne_one)]

/-- φ[t] is a polynomial: φ_i = 0 for i ≥ 18. -/
theorem phi_vanish (i : ℕ) (hi : 18 ≤ i) (g : C2) : phi (ρW 14) (VW wW) i g = 0 := by
  rw [phi_eq, dif_neg (by omega)]

/-- h*₁₀ = 14. -/
theorem hstar_ten : phi (ρW 14) (VW wW) 10 1 = 14 := by
  rw [phi_eq]
  decide

/-- φ₁₀(σ) = −14. -/
theorem phi_ten_σ : phi (ρW 14) (VW wW) 10 σ = -14 := by
  rw [phi_eq, dif_pos (by norm_num)]
  simp [σ_ne_one, tab]

/-- The trivial representation does not occur in φ₁₀. -/
theorem trivialMult_ten : trivialMult (ρW 14) (VW wW) 10 = 0 := by
  unfold trivialMult
  rw [sum_C2, hstar_ten, phi_ten_σ]
  norm_num

/-- 14 copies of the sign representation of C₂: σ acts on ℂ¹⁴ by −1. -/
noncomputable def signRep : Representation ℂ C2 (Fin 14 → ℂ) where
  toFun g := if g = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases C2_cases g with rfl | rfl <;> rcases C2_cases h with rfl | rfl <;>
      simp [σ_ne_one, σ_mul_σ] <;> (ext x i; simp)

/-- φ₁₀ is the character of a representation (14 copies of the sign), and it is nonzero: so φ₁₀
is "nonzero and effective" in the sense of Stapledon's 2023 restatement (arXiv:2311.17273v3,
Conjecture 1.3). -/
theorem phi_ten_isCharacter : IsCharacter (fun g : C2 => (phi (ρW 14) (VW wW) 10 g : ℂ)) := by
  refine ⟨Fin 14 → ℂ, inferInstance, inferInstance, inferInstance, signRep, fun g => ?_⟩
  rcases C2_cases g with rfl | rfl
  · simp [signRep, hstar_ten]
  · simp [signRep, σ_ne_one, phi_ten_σ]

theorem hasFixedInteriorPoint : HasFixedInteriorPoint (ρW 14) (VW wW) :=
  ⟨z0 14, z0_fixed, z0_interior wW (by decide)⟩

/-- **Stapledon's Conjecture 12.4 fails in the special case of a G-fixed interior lattice
point.** -/
theorem not_conjecture124Fixed : ¬ Conjecture124Fixed := by
  intro h
  exact h C2 (Ix 14) (ρW 14) (ℓW 14) (VW wW) (isSetup wW) hasFixedInteriorPoint
    ⟨18, phi_vanish⟩ 10 (by rw [hstar_ten]; norm_num) trivialMult_ten

/-- Hence Conjecture 12.4 fails (this part was already known: see `Statement124.lean`). -/
theorem not_conjecture124 : ¬ Conjecture124 :=
  fun h => not_conjecture124Fixed h.fixed

end Stapledon124
