import Mathlib

/-!
# The permutation-character obstruction for Stapledon's Conjecture 12.2 (arXiv:1003.5875v3)

Stapledon, page 37: "Conjecture 12.2. If φ[t] is effective, then φ[1] is a permutation
representation." A representation of a finite group is a permutation representation when it is
isomorphic to ℂ[X] for a finite G-set X; its character is g ↦ #{x ∈ X | g • x = x}, and a
character determines its representation. So "φ[1] is a permutation representation" says that the
class function φ[1] is the fixed-point count of a finite G-set: `IsPermutationCharacter`.

For G = S₃ × C₅ with C₅ = ⟨z⟩, every permutation character f satisfies
Σ_{p ∈ S₃} sign(p) · f(p, z) ≥ 0 (`sign_sum_nonneg`): since ord p is prime to 5, (p, z) fixes x
exactly when (p, 1) and (1, z) both fix x, so the sum is Σ over z-fixed x of
Σ_{p ∈ Stab_{S₃}(x)} sign(p), and a sum of a sign over a subgroup is 0 or its order.

The class function `phi1` takes at (p, z^j), j ≠ 0, the values 18, 12, 6 for p the identity, a
transposition and a 3-cycle. Its signed sum at z is 18 − 3·12 + 2·6 = −6, so it is not a
permutation character (`not_isPermutationCharacter_phi1`). That φ[1] of the witness polytope has
these values, and that its φ[t] is effective, is a computation (README), not part of this file.
-/

namespace Stapledon122

open Finset Equiv

/-- `f` is the character of a permutation representation: there is a finite G-set X with
`f g = #{x ∈ X | g • x = x}` for every g. -/
def IsPermutationCharacter {H : Type} [Group H] (f : H → ℤ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : MulAction H X),
    ∀ h, f h = ((univ : Finset X).filter (fun x => h • x = x)).card

/-- G = S₃ × C₅. -/
abbrev G := Perm (Fin 3) × Multiplicative (ZMod 5)

/-- The generator z of C₅. -/
def z : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1

theorem perm_pow_six : ∀ p : Perm (Fin 3), p ^ 6 = 1 := by decide +kernel

theorem z_pow_five : z ^ 5 = 1 := by decide

theorem smul_pow_of_smul {X : Type} [MulAction G X] (g : G) (x : X) (h : g • x = x) :
    ∀ n : ℕ, (g ^ n) • x = x
  | 0 => by simp
  | n + 1 => by rw [pow_succ, mul_smul, h, smul_pow_of_smul g x h n]

/-- (p, z) fixes x exactly when (p, 1) and (1, z) both fix x, because ord p divides 6. -/
theorem fixed_iff {X : Type} [MulAction G X] (p : Perm (Fin 3)) (x : X) :
    ((p, z) : G) • x = x ↔ ((p, 1) : G) • x = x ∧ ((1, z) : G) • x = x := by
  constructor
  · intro h
    have h25 := smul_pow_of_smul _ x h 25
    have h6 := smul_pow_of_smul _ x h 6
    have hp25 : p ^ 25 = p := by
      rw [show (25 : ℕ) = 6 * 4 + 1 from rfl, pow_succ, pow_mul, perm_pow_six, one_pow, one_mul]
    have hz25 : z ^ 25 = 1 := by
      rw [show (25 : ℕ) = 5 * 5 from rfl, pow_mul, z_pow_five, one_pow]
    have hz6 : z ^ 6 = z := by
      rw [show (6 : ℕ) = 5 + 1 from rfl, pow_succ, z_pow_five, one_mul]
    have e25 : ((p, z) : G) ^ 25 = (p, 1) := by
      rw [Prod.pow_mk, hp25, hz25]
    have e6 : ((p, z) : G) ^ 6 = (1, z) := by
      rw [Prod.pow_mk, perm_pow_six, hz6]
    rw [e25] at h25
    rw [e6] at h6
    exact ⟨h25, h6⟩
  · rintro ⟨h1, h2⟩
    have e : ((p, z) : G) = (p, 1) * (1, z) := by ext1 <;> simp
    rw [e, mul_smul, h2, h1]

/-- For a fixed x, Σ_{p : (p,1) • x = x} sign(p) ≥ 0: the stabiliser is a subgroup, and a sign
summed over a subgroup is 0 or its order. -/
theorem stab_sign_sum_nonneg {X : Type} [DecidableEq X] [MulAction G X] (x : X) :
    0 ≤ ∑ p : Perm (Fin 3), (if ((p, 1) : G) • x = x then (Perm.sign p : ℤ) else 0) := by
  by_cases hodd : ∃ h : Perm (Fin 3), ((h, 1) : G) • x = x ∧ Perm.sign h = -1
  · obtain ⟨h, hx, hs⟩ := hodd
    have key : (∑ p : Perm (Fin 3), (if ((p, 1) : G) • x = x then (Perm.sign p : ℤ) else 0)) =
        - ∑ p : Perm (Fin 3), (if ((p, 1) : G) • x = x then (Perm.sign p : ℤ) else 0) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft h)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      have hiff : ((h * q, 1) : G) • x = x ↔ ((q, 1) : G) • x = x := by
        have e : ((h * q, 1) : G) = (h, 1) * (q, 1) := by ext1 <;> simp
        rw [e, mul_smul]
        constructor
        · intro hq
          rw [eq_inv_smul_iff.mpr hq]
          exact inv_smul_eq_iff.mpr hx.symm
        · intro hq
          rw [hq, hx]
      show (if ((h * q, 1) : G) • x = x then (Perm.sign (h * q) : ℤ) else 0) =
        -(if ((q, 1) : G) • x = x then (Perm.sign q : ℤ) else 0)
      by_cases hq : ((q, 1) : G) • x = x
      · rw [if_pos (hiff.mpr hq), if_pos hq, Perm.sign_mul, hs]
        simp
      · rw [if_neg (fun h' => hq (hiff.mp h')), if_neg hq]
        simp
    linarith
  · push Not at hodd
    apply Finset.sum_nonneg
    intro p _
    split_ifs with hp
    · rcases Int.units_eq_one_or (Perm.sign p) with h | h
      · rw [h]; simp
      · exact absurd h (hodd p hp)
    · exact le_rfl

/-- For every finite G-set X: Σ_{p ∈ S₃} sign(p) · #{x | (p, z) • x = x} ≥ 0. -/
theorem sign_sum_nonneg (X : Type) [Fintype X] [DecidableEq X] [MulAction G X] :
    0 ≤ ∑ p : Perm (Fin 3),
      (Perm.sign p : ℤ) * (((univ : Finset X).filter (fun x => ((p, z) : G) • x = x)).card : ℤ) := by
  have h : (∑ p : Perm (Fin 3),
      (Perm.sign p : ℤ) * (((univ : Finset X).filter (fun x => ((p, z) : G) • x = x)).card : ℤ)) =
      ∑ x : X, (if ((1, z) : G) • x = x then
        ∑ p : Perm (Fin 3), (if ((p, 1) : G) • x = x then (Perm.sign p : ℤ) else 0) else 0) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs with hz
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases hp : ((p, 1) : G) • x = x
      · rw [if_pos ((fixed_iff p x).mpr ⟨hp, hz⟩), if_pos hp, mul_one]
      · rw [if_neg (fun h' => hp ((fixed_iff p x).mp h').1), if_neg hp, mul_zero]
    · apply Finset.sum_eq_zero
      intro p _
      rw [if_neg (fun h' => hz ((fixed_iff p x).mp h').2)]
      simp
  rw [h]
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact stab_sign_sum_nonneg x
  · exact le_rfl

/-- The sign sum at z of any permutation character of S₃ × C₅ is nonnegative. -/
theorem sign_sum_nonneg_of_isPermutationCharacter (f : G → ℤ) (hf : IsPermutationCharacter f) :
    0 ≤ ∑ p : Perm (Fin 3), (Perm.sign p : ℤ) * f (p, z) := by
  obtain ⟨X, _, _, _, hX⟩ := hf
  simp only [hX]
  exact sign_sum_nonneg X

/-- The conjugacy class of p ∈ S₃: 0 identity, 1 transposition, 2 three-cycle. -/
def cls (p : Perm (Fin 3)) : Fin 3 := if p = 1 then 0 else if p * p = 1 then 1 else 2

/-- φ[1] of the witness (computed in the README and the gate): 4608, 192, 1536 at (p, 1) and
18, 12, 6 at (p, z^j), j ≠ 0, for p the identity, a transposition and a 3-cycle. -/
def phi1 (g : G) : ℤ :=
  if g.2 = 1 then ![4608, 192, 1536] (cls g.1) else ![18, 12, 6] (cls g.1)

theorem phi1_sign_sum : ∑ p : Perm (Fin 3), (Perm.sign p : ℤ) * phi1 (p, z) = -6 := by
  decide +kernel

/-- φ[1] is not a permutation representation. -/
theorem not_isPermutationCharacter_phi1 : ¬ IsPermutationCharacter phi1 := by
  intro h
  have := sign_sum_nonneg_of_isPermutationCharacter phi1 h
  rw [phi1_sign_sum] at this
  omega

end Stapledon122
