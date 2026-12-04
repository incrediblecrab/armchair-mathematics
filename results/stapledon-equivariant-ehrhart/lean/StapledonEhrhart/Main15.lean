import StapledonEhrhart.Statement15
import StapledonEhrhart.Main124

/-!
# The refutation of Clarke and Kölbl's Conjecture 1.5 in the fixed-interior-point case

The witness is the free sum of `StapledonEhrhart/FreeSum.lean` with new weights: n = 16 and
w = (1⁸, 4³, 6³, 10, 13) ∈ ℕ¹⁶ (with the eliminated weight 1, the weight vector is
(1⁹, 4³, 6³, 10, 13) ∈ ℕ¹⁷, W = 62). P = E ⊕ Q has dimension 3 + 16 = 19 in M′ = ℤ²⁰.
`FreeSum.lean` and `FreeSumCount.lean` hold for any positive weights; only the tables here are
specific to w.

* `HQ_wF`: h*_Q = 1 + t + t² + t³ + 2t⁴ + 6t⁵ + 6t⁶ + 12t⁷ + 2t⁸ + 2t⁹ + 12t¹⁰ + 6t¹¹ + 5t¹² + 2t¹³
  + t¹⁴ + t¹⁵ + t¹⁶ = (1 + t) · B(t), from the 62 box heights.
* `phi_eq`: H*[t](1) and H*[t](σ) are explicit polynomials of degree 19.
* `effective`: every H*_m is (trivial multiplicity) · 1 + (sign multiplicity) · sign with both
  multiplicities non-negative integers, so H* is effective.
* H*₁₀(1) = h*₁₀ = 44 and H*₁₀(σ) = −44, so H*₁₀ = 44 · sign and ⟨H*₁₀, 1⟩ = 0.
* `ρW_injective`, `ℓW_fixed`: the action is faithful and fixes the height vector, so the witness
  is an instance of Clarke and Kölbl's setup with a = ℓ, d = 1 and k = 1.
-/

namespace Stapledon15

open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries phi IsSetup IsCharacter)
open Stapledon124 (Ix Wt htk HQ VW ρW ℓW C2 σ C2_cases σ_ne_one σ_mul_σ S3 Sσ Sσ_mul ρW_one ρW_σ
  phi_one phi_σ one_add_X_ne_zero sum_C2 isSetup z0 z0_fixed z0_interior trivialMult)
open Finset Matrix PowerSeries

/-- The weights (1⁸, 4³, 6³, 10, 13) of the 16 basis vertices of Q. -/
def wF : Fin 16 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 6, 6, 6, 10, 13]

theorem Wt_wF : Wt wF = 62 := by decide +kernel

/-- htk k for k < 62. -/
def tblF : Fin 62 → ℕ :=
  ![0, 1, 2, 3, 4, 4, 5, 5, 6, 7, 7, 5, 6, 6, 7, 7, 5, 6, 7, 7, 7, 5, 6, 7, 7, 7, 8, 9, 10, 10, 11,
    5, 6, 7, 7, 8, 9, 10, 10, 10, 11, 12, 10, 10, 10, 11, 12, 10, 10, 11, 11, 12, 10, 10, 11, 12,
    12, 13, 13, 14, 15, 16]

theorem htk_wF : ∀ k : Fin 62, htk wF k = tblF k := by decide +kernel

/-- h*_Q / (1 + t). -/
noncomputable def BF : PowerSeries ℤ :=
  1 + X ^ 2 + 2 * X ^ 4 + 4 * X ^ 5 + 2 * X ^ 6 + 10 * X ^ 7 - 8 * X ^ 8 + 10 * X ^ 9 +
    2 * X ^ 10 + 4 * X ^ 11 + X ^ 12 + X ^ 13 + X ^ 15

theorem HQ_wF : HQ wF = (1 + X) * BF := by
  unfold HQ
  rw [Fin.sum_univ_eq_sum_range (fun k => (X : PowerSeries ℤ) ^ htk wF k), Wt_wF,
    ← Fin.sum_univ_eq_sum_range (fun k => (X : PowerSeries ℤ) ^ htk wF k) 62]
  simp only [htk_wF]
  simp [Fin.sum_univ_succ, tblF, BF]
  ring

/-- Coefficients of H*[t](1) (`true`) and H*[t](σ) (`false`). -/
def tabF : Bool → Fin 20 → ℤ
  | true => ![1, 6, 11, 12, 13, 22, 47, 74, 98, 78, 44, 78, 97, 69, 42, 21, 13, 11, 6, 1]
  | false => ![1, 0, 7, 0, 9, 4, 15, 34, 6, 74, -44, 74, 5, 35, 8, 11, 1, 7, 0, 1]

noncomputable def tabPolyF (b : Bool) : PowerSeries ℤ :=
  ∑ k : Fin 20, PowerSeries.C (tabF b k) * X ^ (k : ℕ)

theorem phiSeries_one : phiSeries (ρW 16) (VW wF) 1 = tabPolyF true := by
  rw [phi_one, HQ_wF]
  norm_num [tabPolyF, tabF, BF, Fin.sum_univ_succ, map_ofNat]
  ring

theorem phiSeries_σ : phiSeries (ρW 16) (VW wF) σ = tabPolyF false := by
  apply mul_left_cancel₀ one_add_X_ne_zero
  rw [phi_σ, HQ_wF]
  norm_num [tabPolyF, tabF, BF, Fin.sum_univ_succ, map_ofNat]
  ring

theorem phiSeries_eq (g : C2) : phiSeries (ρW 16) (VW wF) g = tabPolyF (decide (g = 1)) := by
  rcases C2_cases g with rfl | rfl
  · exact phiSeries_one
  · rw [phiSeries_σ]
    simp [σ_ne_one]

theorem phi_eq (i : ℕ) (g : C2) :
    phi (ρW 16) (VW wF) i g = if h : i < 20 then tabF (decide (g = 1)) ⟨i, h⟩ else 0 := by
  have coeffMono (a : ℤ) (k : ℕ) :
      PowerSeries.coeff i (PowerSeries.C a * PowerSeries.X ^ k) = if k = i then a else 0 := by
    first
    | rw [PowerSeries.coeff_C_mul_X_pow]
    | rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    all_goals
      by_cases h : k = i
      · subst k; simp
      · simp [h, Ne.symm h]
  rw [phi, phiSeries_eq, tabPolyF, map_sum]
  by_cases hi : i < 20
  · rw [dif_pos hi]
    let j : Fin 20 := ⟨i, hi⟩
    calc
      _ = PowerSeries.coeff i (PowerSeries.C (tabF (decide (g = 1)) j) * PowerSeries.X ^ (j : ℕ)) := by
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

/-- H*[t] is a polynomial: H*_i = 0 for i ≥ 20. -/
theorem phi_vanish (i : ℕ) (hi : 20 ≤ i) (g : C2) : phi (ρW 16) (VW wF) i g = 0 := by
  rw [phi_eq, dif_neg (by omega)]

/-- Multiplicities of the trivial character in H*_m, m < 20. -/
def trivF : Fin 20 → ℕ := ![1, 3, 9, 6, 11, 13, 31, 54, 52, 76, 0, 76, 51, 52, 25, 16, 7, 9, 3, 1]

/-- Multiplicities of the sign character in H*_m, m < 20. -/
def signF : Fin 20 → ℕ := ![0, 3, 2, 6, 2, 9, 16, 20, 46, 2, 44, 2, 46, 17, 17, 5, 6, 2, 3, 0]

theorem tabF_split : ∀ k : Fin 20,
    tabF true k = trivF k + signF k ∧ tabF false k = trivF k - signF k := by decide +kernel

/-- a copies of the trivial representation of C₂ plus b copies of the sign: σ acts on ℂ^a × ℂ^b
by (1, −1). -/
noncomputable def c2Rep (a b : ℕ) : Representation ℂ C2 ((Fin a → ℂ) × (Fin b → ℂ)) where
  toFun g := if g = 1 then 1 else LinearMap.prodMap LinearMap.id (-LinearMap.id)
  map_one' := if_pos rfl
  map_mul' g h := by
    let T : Module.End ℂ ((Fin a → ℂ) × (Fin b → ℂ)) :=
      LinearMap.prodMap LinearMap.id (-LinearMap.id)
    have hT : T * T = 1 := by
      apply LinearMap.ext
      intro x
      exact Prod.ext rfl (neg_neg x.2)
    change (if g * h = 1 then 1 else T) =
      (if g = 1 then 1 else T) * (if h = 1 then 1 else T)
    rcases C2_cases g with rfl | rfl <;> rcases C2_cases h with rfl | rfl <;>
      simp [σ_ne_one, σ_mul_σ, hT]

/-- A class function on C₂ with f(1) = a + b and f(σ) = a − b, for natural numbers a and b, is the
character of a representation (`c2Rep a b`). -/
theorem isCharacter_C2 (f : C2 → ℤ) (a b : ℕ) (h1 : f 1 = a + b) (hσ : f σ = a - b) :
    IsCharacter (fun g => (f g : ℂ)) := by
  refine ⟨(Fin a → ℂ) × (Fin b → ℂ), inferInstance, inferInstance, inferInstance,
    c2Rep a b, ?_⟩
  intro g
  change LinearMap.trace ℂ _ (c2Rep a b g) = (f g : ℂ)
  rcases C2_cases g with rfl | rfl
  · rw [map_one]
    change LinearMap.trace ℂ ((Fin a → ℂ) × (Fin b → ℂ)) LinearMap.id = _
    simp [h1, LinearMap.trace_id, Module.finrank_prod]
  · let A : Module.End ℂ (Fin a → ℂ) := LinearMap.id
    let B : Module.End ℂ (Fin b → ℂ) := -LinearMap.id
    have hs : c2Rep a b σ = A.prodMap B := by
      simp [c2Rep, σ_ne_one, A, B]
    rw [hs, hσ]
    calc
      _ = LinearMap.trace ℂ _ A + LinearMap.trace ℂ _ B := by
        exact LinearMap.trace_prodMap' A B
      _ = _ := by
        simp [A, B, LinearMap.trace_id, sub_eq_add_neg]

/-- **H*[t] is effective**: every coefficient is the character of a representation, trivF m copies
of the trivial representation plus signF m copies of the sign (none for m ≥ 20). -/
theorem effective : PhiIsEffective (ρW 16) (VW wF) := by
  intro m
  by_cases hm : m < 20
  · obtain ⟨h1, h2⟩ := tabF_split ⟨m, hm⟩
    refine isCharacter_C2 (fun g => phi (ρW 16) (VW wF) m g) (trivF ⟨m, hm⟩) (signF ⟨m, hm⟩) ?_ ?_
    · show phi (ρW 16) (VW wF) m 1 = _
      rw [phi_eq, dif_pos hm]
      simpa using h1
    · show phi (ρW 16) (VW wF) m σ = _
      rw [phi_eq, dif_pos hm]
      simpa [σ_ne_one] using h2
  · refine isCharacter_C2 (fun g => phi (ρW 16) (VW wF) m g) 0 0 ?_ ?_ <;>
      simp [phi_vanish m (by omega)]

/-- h*₁₀ = 44. -/
theorem hstar_ten : phi (ρW 16) (VW wF) 10 1 = 44 := by
  rw [phi_eq]
  decide

/-- H*₁₀(σ) = −44. -/
theorem phi_ten_σ : phi (ρW 16) (VW wF) 10 σ = -44 := by
  rw [phi_eq, dif_pos (by norm_num)]
  simp [σ_ne_one, tabF]

/-- The trivial representation does not occur in H*₁₀. -/
theorem trivialMult_ten : trivialMult (ρW 16) (VW wF) 10 = 0 := by
  unfold trivialMult
  rw [sum_C2, hstar_ten, phi_ten_σ]
  norm_num

/-- The action is faithful: G = C₂ is a subgroup of GL(ℤ^(Ix n)), as in Clarke and Kölbl's setup. -/
theorem ρW_injective (n : ℕ) : Function.Injective (ρW n) := by
  have hne : Sσ n ≠ 1 := by
    intro h
    have e := congrArg (fun M : Matrix (Ix n) (Ix n) ℤ =>
      M (Sum.inl 0) (Sum.inl 0)) h
    change (-1 : ℤ) = 1 at e
    norm_num at e
  intro g h e
  rcases C2_cases g with rfl | rfl <;> rcases C2_cases h with rfl | rfl
  · rfl
  · exact (hne (by simpa only [ρW_one, ρW_σ] using e.symm)).elim
  · exact (hne (by simpa only [ρW_one, ρW_σ] using e)).elim
  · rfl

/-- The height vector a = ℓ is fixed by G, so P lies in Clarke and Kölbl's (k/d)a + A^⊥ with
d = a ⬝ᵥ a = 1 and k = 1. -/
theorem ℓW_fixed (n : ℕ) (g : C2) : ρW n g *ᵥ ℓW n = ℓW n := by
  rcases C2_cases g with rfl | rfl
  · simp only [ρW_one, Matrix.one_mulVec]
  · rw [ρW_σ]
    funext i
    rcases i with i | (i | ⟨⟩) <;>
      simp [Sσ, ℓW, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks, Matrix.one_apply]

/-- **Clarke and Kölbl's Conjecture 1.5 fails in Stapledon's special case of a G-fixed interior
lattice point**, with H* an effective polynomial. -/
theorem not_conjecture15Fixed : ¬ Conjecture15Fixed := by
  intro h
  exact h C2 (Ix 16) (ρW 16) (ℓW 16) (VW wF) (ρW_injective 16) (ℓW_fixed 16) (isSetup wF)
    ⟨z0 16, z0_fixed, z0_interior wF (by decide)⟩ ⟨20, phi_vanish⟩ effective 10
    (by rw [hstar_ten]; norm_num) trivialMult_ten

/-- Hence the printed Conjecture 1.5 fails (already known: Clarke and Kölbl's Example 1.6). -/
theorem not_conjecture15 : ¬ Conjecture15 :=
  fun h => not_conjecture15Fixed h.fixed

end Stapledon15
