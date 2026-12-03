import StapledonEhrhart.Series
import StapledonEhrhart.ClassFunction
import StapledonEhrhart.Characters

/-!
# φ[t] of the witness, its effectiveness, and the refutation of Conjecture 12.2

* `phiSeries_rep`: at the fifteen representatives (p, z) with p ∈ {1, (0 1), (0 1 2)}, φ[t] is the
  explicit polynomial `phiPoly`, by power series algebra from the Ehrhart series and the
  determinants.
* `phi_eq`: since φ is a class function and every element is conjugate to a representative,
  φ_i(g) is read from the table `polyTab`; φ_i = 0 for i ≥ 9.
* `effective`: φ_i = Σ mult(i, a, b) · χ_a ⊠ χ_b with nonnegative integer multiplicities, so every
  φ_i is the character of a representation.
* `phi_sum`: φ[1] = Σ_{i<9} φ_i is the class function `phi1` of `Obstruction.lean`, which is not a
  permutation character.
* `not_conjecture122`: Conjecture 12.2 is false.
-/

namespace Stapledon122

open Finset Matrix Equiv
open scoped Pointwise

/-! ### φ[t] at the fifteen representatives -/

/-- Coefficients of φ[t](g) for g = (p, z^j): p of class c (identity, transposition, 3-cycle), and
j = 0 (`true`) or j ≠ 0 (`false`). -/
def polyTab : Fin 3 → Bool → Fin 9 → ℤ
  | 0, true => ![1, 24, 198, 704, 1386, 1360, 710, 200, 25]
  | 1, true => ![1, 2, 16, 22, 66, 30, 40, 10, 5]
  | 2, true => ![1, 21, 132, 251, 366, 355, 260, 125, 25]
  | 0, false => ![1, 4, 8, 4, 1, 0, 0, 0, 0]
  | 1, false => ![1, 2, 6, 2, 1, 0, 0, 0, 0]
  | 2, false => ![1, 1, 2, 1, 1, 0, 0, 0, 0]

noncomputable def phiPoly (c : Fin 3) (b : Bool) : PowerSeries ℤ :=
  ∑ k : Fin 9, PowerSeries.C (polyTab c b k) * PowerSeries.X ^ (k : ℕ)

def repS3 : Fin 3 → Perm (Fin 3) := ![1, swap 0 1, finRotate 3]

section

local notation "Y" => (PowerSeries.X : PowerSeries ℤ)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem invOne_mul : I 1 * (1 - Y) = 1 := by
  simpa only [pow_one] using I_mul 1 (by decide)

private noncomputable def qFactor (p : Perm (Fin 3)) : PowerSeries ℤ :=
  gs (dQ p) * (((p⁻¹.permMatrix ℤ).charpolyRev : PowerSeries ℤ) * (1 - Y) ^ 2)

private theorem qFactor_one :
    qFactor 1 = 1 + 4 * Y + 8 * Y ^ 2 + 4 * Y ^ 3 + Y ^ 4 := by
  rw [qFactor, charpolyRev_Q1,
    gs_dQ _ _ _ gsT_one_0.1 gsT_one_1.1 gsT_one_0.2 gsT_one_1.2]
  simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
  calc
    _ = (1 + 4 * Y + 8 * Y ^ 2 + 4 * Y ^ 3 + Y ^ 4) * (I 1 * (1 - Y)) ^ 5 := by ring
    _ = _ := by simp only [invOne_mul, one_pow, mul_one]

private theorem qFactor_swap :
    qFactor (swap 0 1) = 1 + 2 * Y + 6 * Y ^ 2 + 2 * Y ^ 3 + Y ^ 4 := by
  have h12 : I 1 = (1 + Y) * I 2 := by
    calc
      I 1 = I 1 * (I 2 * (1 - Y ^ 2)) := by rw [I_mul 2 (by decide), mul_one]
      _ = (1 + Y) * I 2 * (I 1 * (1 - Y)) := by ring
      _ = _ := by rw [invOne_mul, mul_one]
  rw [qFactor, charpolyRev_Qswap,
    gs_dQ _ _ _ gsT_swap_0.1 gsT_swap_1.1 gsT_swap_0.2 gsT_swap_1.2, h12]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X]
  calc
    _ = (1 + 2 * Y + 6 * Y ^ 2 + 2 * Y ^ 3 + Y ^ 4) * (I 2 * (1 - Y ^ 2)) ^ 4 := by ring
    _ = _ := by simp only [I_mul 2 (by decide), one_pow, mul_one]

private theorem qFactor_cyc :
    qFactor (finRotate 3) = 1 + Y + 2 * Y ^ 2 + Y ^ 3 + Y ^ 4 := by
  rw [qFactor, charpolyRev_Qcyc,
    gs_dQ _ _ _ gsT_cyc_0.1 gsT_cyc_1.1 gsT_cyc_0.2 gsT_cyc_1.2]
  simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_one, Polynomial.coe_X]
  calc
    _ = (1 + Y + 2 * Y ^ 2 + Y ^ 3 + Y ^ 4) *
        (I 1 * (1 - Y)) * (I 3 * (1 - Y ^ 3)) ^ 2 := by ring
    _ = _ := by simp only [invOne_mul, I_mul 3 (by decide), one_pow, mul_one]

private theorem phiSeries_factors (p : Perm (Fin 3)) (z : Multiplicative (ZMod 5)) :
    phiSeries ρW VW (p, z) = qFactor p *
      (if z = 1 then
        if Perm.sign p = 1 then (1 + 10 * Y + 5 * Y ^ 2) ^ 2 else 1 + 10 * Y ^ 2 + 5 * Y ^ 4
       else 1) := by
  have blocks {SR : Type} {PR : (RIdx → ℤ) → Prop} (pr : Param SR (RIdx → ℤ) PR LR)
      (hpr : ∀ r, PR r ↔ PR0 r ∧ FixR (p, z) r) :
      phiSeries ρW VW (p, z) = qFactor p *
        (gs pr.d * (((piR (p, z))⁻¹.permMatrix ℤ).charpolyRev : PowerSeries ℤ)) := by
    rw [phiSeries, ehrhart_of_params p z pr hpr, charpolyRev_ρW]
    simp only [qFactor, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X]
    ring
  have hee : gs paramRee.d * (1 - Y) ^ 10 = (1 + 10 * Y + 5 * Y ^ 2) ^ 2 := by
    rw [gs_Ree]
    calc
      _ = (1 + 10 * Y + 5 * Y ^ 2) ^ 2 * (I 1 * (1 - Y)) ^ 10 := by ring
      _ = _ := by simp only [invOne_mul, one_pow, mul_one]
  have ho0 : gs paramRo0.d * (1 - Y ^ 2) ^ 5 = 1 + 10 * Y ^ 2 + 5 * Y ^ 4 := by
    rw [gs_Ro0, mul_assoc, ← mul_pow, I_mul 2 (by decide), one_pow, mul_one]
  have hez : gs paramRez.d * (1 - Y ^ 5) ^ 2 = 1 := by
    rw [gs_Rez, ← mul_pow, I_mul 5 (by decide), one_pow]
  have hoz : gs paramRoz.d * (1 - Y ^ 10) = 1 := by
    rw [gs_Roz, I_mul 10 (by decide)]
  rcases Int.units_eq_one_or (Perm.sign p) with hp | hp
  · by_cases hz : z = 1
    · subst z
      rw [blocks paramRee (fun r => by rw [FixR_even_one p hp r, and_true])]
      simp only [charpolyRev_R, if_pos hp, if_pos rfl, ↓reduceIte, Polynomial.coe_pow,
        Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, hee]
    · rw [blocks paramRez (fun r => by rw [FixR_even_ne p hp z hz r])]
      simp only [charpolyRev_R, if_pos hp, if_neg hz, Polynomial.coe_pow, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_X, hez]
  · have hn : Perm.sign p ≠ 1 := by rw [hp] <;> decide
    by_cases hz : z = 1
    · subst z
      rw [blocks paramRo0 (fun r => by rw [FixR_odd_one p hp r])]
      simp only [charpolyRev_R, if_neg hn, if_pos rfl, ↓reduceIte, Polynomial.coe_pow,
        Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, ho0]
    · rw [blocks paramRoz (fun r => by rw [FixR_odd_ne p hp z hz r])]
      simp only [charpolyRev_R, if_neg hn, if_neg hz, Polynomial.coe_sub, Polynomial.coe_pow,
        Polynomial.coe_one, Polynomial.coe_X, hoz]

theorem phiSeries_rep (c : Fin 3) (z : Multiplicative (ZMod 5)) :
    phiSeries ρW VW (repS3 c, z) = phiPoly c (decide (z = 1)) := by
  fin_cases c
  · change phiSeries ρW VW (1, z) = phiPoly 0 (decide (z = 1))
    have hp : Perm.sign (1 : Perm (Fin 3)) = 1 := by decide
    rw [phiSeries_factors, qFactor_one, if_pos hp]
    by_cases hz : z = 1 <;>
      norm_num [hz, phiPoly, Fin.sum_univ_succ, polyTab, map_ofNat] <;> ring
  · change phiSeries ρW VW (swap 0 1, z) = phiPoly 1 (decide (z = 1))
    have hp : Perm.sign (swap (0 : Fin 3) 1) ≠ 1 := by decide
    rw [phiSeries_factors, qFactor_swap, if_neg hp]
    by_cases hz : z = 1 <;>
      norm_num [hz, phiPoly, Fin.sum_univ_succ, polyTab, map_ofNat] <;> ring
  · change phiSeries ρW VW (finRotate 3, z) = phiPoly 2 (decide (z = 1))
    have hp : Perm.sign (finRotate 3) = 1 := by decide
    rw [phiSeries_factors, qFactor_cyc, if_pos hp]
    by_cases hz : z = 1 <;>
      norm_num [hz, phiPoly, Fin.sum_univ_succ, polyTab, map_ofNat] <;> ring

end

theorem conj_rep : ∀ g : G, ∃ h : G, g = h * (repS3 (cls g.1), g.2) * h⁻¹ := by
  decide +kernel

theorem phi_eq (i : ℕ) (g : G) :
    phi ρW VW i g = if h : i < 9 then polyTab (cls g.1) (decide (g.2 = 1)) ⟨i, h⟩ else 0 := by
  have coeffMono (a : ℤ) (k : ℕ) :
      PowerSeries.coeff i (PowerSeries.C a * PowerSeries.X ^ k) = if k = i then a else 0 := by
    first
    | rw [PowerSeries.coeff_C_mul_X_pow]
    | rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    all_goals
      by_cases h : k = i
      · subst k; simp
      · simp [h, Ne.symm h]
  obtain ⟨u, hu⟩ := conj_rep g
  have e := (congrArg (phi ρW VW i) hu).trans
    (phi_conj ρW VW isSetup.invariant i (repS3 (cls g.1), g.2) u)
  rw [e, phi, phiSeries_rep, phiPoly, map_sum]
  by_cases hi : i < 9
  · rw [dif_pos hi]
    let j : Fin 9 := ⟨i, hi⟩
    calc
      _ = PowerSeries.coeff i (PowerSeries.C (polyTab (cls g.1) (decide (g.2 = 1)) j) *
          PowerSeries.X ^ (j : ℕ)) := by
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

/-! ### Effectiveness -/

/-- Multiplicities of (trivial, sign, standard) ⊠ (trivial, Ψ) in φ_i, Ψ the sum of the four
nontrivial characters of C₅. -/
def mult : Fin 9 → Fin 3 → Fin 2 → ℕ
  | 0 => ![![1, 0], ![0, 0], ![0, 0]]
  | 1 => ![![4, 2], ![2, 2], ![1, 0]]
  | 2 => ![![21, 16], ![13, 14], ![6, 4]]
  | 3 => ![![44, 42], ![38, 38], ![31, 30]]
  | 4 => ![![78, 77], ![64, 64], ![68, 68]]
  | 5 => ![![72, 72], ![66, 66], ![67, 67]]
  | 6 => ![![45, 45], ![37, 37], ![30, 30]]
  | 7 => ![![16, 16], ![14, 14], ![5, 5]]
  | 8 => ![![3, 3], ![2, 2], ![0, 0]]

theorem polyTab_comb : ∀ i : Fin 9, ∀ g : G,
    polyTab (cls g.1) (decide (g.2 = 1)) i =
      ∑ a, ∑ b, (mult i a b : ℤ) * (chiS3 a g.1 * chiC5 b g.2) := by
  decide +kernel

theorem effective (i : ℕ) : IsCharacter (fun g : G => (phi ρW VW i g : ℂ)) := by
  by_cases hi : i < 9
  · apply isCharacter_congr (isCharacter_comb (mult ⟨i, hi⟩))
    intro g
    simp only [phi_eq, dif_pos hi, polyTab_comb]
  · apply isCharacter_congr (isCharacter_zero (H := G))
    intro g
    simp [phi_eq, hi]

theorem phi_vanish (i : ℕ) (hi : 9 ≤ i) (g : G) : phi ρW VW i g = 0 := by
  simp [phi_eq, not_lt_of_ge hi]

theorem phi_sum (g : G) : ∑ i ∈ Finset.range 9, phi ρW VW i g = phi1 g := by
  simp only [phi_eq]
  revert g
  decide +kernel

/-- Stapledon's Conjecture 12.2 is false. -/
theorem not_conjecture122 : ¬ Conjecture122 := by
  intro h
  have := h G Idx ρW ℓW VW isSetup effective 9 (fun i hi g => phi_vanish i hi g)
  have hfun : (fun g => ∑ i ∈ Finset.range 9, phi ρW VW i g) = phi1 := funext phi_sum
  rw [hfun] at this
  exact not_isPermutationCharacter_phi1 this
end Stapledon122
