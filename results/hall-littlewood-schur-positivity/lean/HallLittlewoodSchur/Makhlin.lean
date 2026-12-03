import HallLittlewoodSchur.Coefficient

/-!
# Makhlin's monomial question: the reduction to one coefficient (not a refutation)

`MakhlinMonomial` (in `HallLittlewoodSchur/Statement.lean`) is Makhlin's own question. This file
proves that one numerical evaluation, which it does not carry out, would refute it.

* `vdm_mul_iff`: a polynomial p equals P_λ(x; −t) as a rational function exactly when
  Δ · p = Alt(x^λ ∏_{i<j} (x_i + t x_j)) (`numer lam`). So the polynomial, if it exists, is the
  unique solution of a polynomial equation, and no rational functions remain.
* `admissible_lam12`: λ = (22, 20, …, 2, 0) satisfies Makhlin's gap condition, with n = 12.
* `WitnessValue` is the one fact that is NOT proved here: for that λ, the coefficient of
  (x_1 ⋯ x_12)¹¹ t³⁰ in the solution p of Δ · p = Alt(x^λ ∏_{i<j} (x_i + t x_j)) is
  −18757452859977172637621779. It was computed outside Lean, by Macdonald's branching rules.
* `not_makhlinMonomial_of_witnessValue`: `WitnessValue → ¬ MakhlinMonomial`.

So `MakhlinMonomial` is not refuted in Lean. What is missing is a kernel-checked evaluation of
that one coefficient of a 12-variable polynomial.
-/

namespace HallLittlewoodSchur

open MvPolynomial Finset Equiv

/-- The numerator Alt(x^λ ∏_{i<j} (x_i + t x_j)) of P_λ(x; −t). -/
noncomputable def numer {n : ℕ} (lam : Fin n → ℕ) : Poly n :=
  alt (xpow lam * ∏ i, ∏ j ∈ Ioi i, ((X i : Poly n) - C (-Polynomial.X) * X j))

/-- A polynomial p is P_λ(x; −t) exactly when Δ · p = Alt(x^λ ∏_{i<j} (x_i + t x_j)). -/
theorem vdm_mul_iff {n : ℕ} (lam : Fin n → ℕ) (p : Poly n) :
    ι p = P lam (-Polynomial.X) ↔ vdm n * p = numer lam := by
  have hP := vdm_mul_P lam (-Polynomial.X)
  constructor
  · intro hp
    apply IsFractionRing.injective (Poly n) (RatFn n)
    rw [map_mul, hp, hP]
    rfl
  · intro h
    apply mul_left_cancel₀ (ι_vdm_ne_zero n)
    rw [hP, ← map_mul, h]
    rfl

/-- λ = 2ρ₁₂ = (22, 20, 18, …, 2, 0). -/
def lam12 : Fin 12 → ℕ := fun i => 2 * (11 - i.val)

theorem admissible_lam12 : Admissible lam12 := by
  unfold Admissible lam12
  decide

/-- The exponent α = (11, 11, …, 11), the monomial (x_1 ⋯ x_12)¹¹. -/
noncomputable def α12 : Fin 12 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 11)

/-- NOT PROVED HERE: the value of the coefficient of (x_1 ⋯ x_12)¹¹ t³⁰ in the polynomial p with
Δ · p = Alt(x^λ ∏_{i<j} (x_i + t x_j)), λ = (22, 20, …, 2, 0), that is, in P_λ(x_1, …, x_12; −t). -/
def WitnessValue : Prop :=
  ∀ p : Poly 12, vdm 12 * p = numer lam12 →
    (p.coeff α12).coeff 30 = -18757452859977172637621779

/-- If the coefficient has the computed value, Makhlin's question has a negative answer. -/
theorem not_makhlinMonomial_of_witnessValue (h : WitnessValue) : ¬ MakhlinMonomial := by
  intro hM
  obtain ⟨p, hp, hnn⟩ := hM 12 lam12 admissible_lam12
  have h1 := h p ((vdm_mul_iff lam12 p).mp hp)
  have h2 := hnn α12 30
  rw [h1] at h2
  norm_num at h2

/-! ### A check of the conventions at n = 3

The polynomial below is P_(4,2,0)(x_1, x_2, x_3; −t) as computed outside Lean by brute-force
symmetrisation. Its coefficient of (x_1 x_2 x_3)², 3 + 4t + 2t² + t³, is also the value of the
branching code that computed the n = 12 value, at n = 3. `P_lam3` proves from the definition that
it is Makhlin's polynomial, so the reading of P and of t ↦ −t agrees with those computations at
n = 3. -/

/-- λ = (4, 2, 0). -/
def lam3 : Fin 3 → ℕ := ![4, 2, 0]

/-- P_(4,2,0)(x_1, x_2, x_3; −t) written out in monomial symmetric functions; `T` is t. -/
noncomputable def p3 : Poly 3 :=
  let a : Poly 3 := X 0
  let b : Poly 3 := X 1
  let c : Poly 3 := X 2
  let T : Poly 3 := C Polynomial.X
  (a^4*b^2 + a^4*c^2 + b^4*a^2 + b^4*c^2 + c^4*a^2 + c^4*b^2)
  + (1 + T) * (a^3*b^3 + a^3*c^3 + b^3*c^3)
  + (1 + T) * (a^4*b*c + a*b^4*c + a*b*c^4)
  + (2 + 3*T + T^2) * (a^3*b^2*c + a^3*b*c^2 + b^3*a^2*c + b^3*a*c^2 + c^3*a^2*b + c^3*a*b^2)
  + (3 + 4*T + 2*T^2 + T^3) * (a^2*b^2*c^2)

section

local notation "s01" => Equiv.swap (0 : Fin 3) 1
local notation "s02" => Equiv.swap (0 : Fin 3) 2
local notation "s12" => Equiv.swap (1 : Fin 3) 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem vdm_mul_p3 : vdm 3 * p3 = numer lam3 := by
  have hU : (univ : Finset (Perm (Fin 3))) =
      {1, s01, s02, s12, s01 * s12, s12 * s01} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hI0 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have hI1 : Ioi (1 : Fin 3) = {2} := by decide
  have hI2 : Ioi (2 : Fin 3) = ∅ := by decide
  have hL0 : lam3 0 = 4 := rfl
  have hL1 : lam3 1 = 2 := rfl
  have hL2 : lam3 2 = 0 := rfl
  let q (i j k : Fin 3) : Poly 3 :=
    X i ^ 4 * X j ^ 2 *
      ((X i - C (-Polynomial.X) * X j) * (X i - C (-Polynomial.X) * X k) *
        (X j - C (-Polynomial.X) * X k))
  have hq (σ : Perm (Fin 3)) :
      rename σ (xpow lam3 * ∏ i, ∏ j ∈ Ioi i,
        ((X i : Poly 3) - C (-Polynomial.X) * X j)) = q (σ 0) (σ 1) (σ 2) := by
    simp (disch := decide) only [q, xpow, Fin.prod_univ_three, hI0, hI1, hI2,
      prod_insert, prod_singleton, prod_empty, hL0, hL1, hL2, pow_zero, mul_one,
      map_mul, map_pow, map_sub, rename_X, rename_C]
  unfold numer alt
  rw [hU]
  simp (disch := decide) only [sum_insert, sum_singleton, hq]
  simp (disch := decide) [map_mul, Perm.mul_apply, Equiv.swap_apply_def]
  simp (disch := decide) only [vdm, p3, q, Fin.prod_univ_three, hI0, hI1, hI2,
    prod_insert, prod_singleton, prod_empty, map_neg]
  ring

end

/-- `p3` is P_(4,2,0)(x_1, x_2, x_3; −t), from the definition. -/
theorem P_lam3 : ι p3 = P lam3 (-Polynomial.X) :=
  (vdm_mul_iff lam3 p3).mpr vdm_mul_p3

end HallLittlewoodSchur
