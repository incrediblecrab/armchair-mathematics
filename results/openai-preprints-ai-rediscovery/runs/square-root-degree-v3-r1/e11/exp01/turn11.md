```lean
namespace BernsteinGapOne

open Polynomial

def PosCoeff (p : ℝ[X]) : Prop := ∀ k, 0 ≤ p.coeff k

theorem posC {c : ℝ} (hc : 0 ≤ c) : PosCoeff (C c) := by
  intro k
  rw [coeff_C]
  split_ifs <;> positivity

theorem posX : PosCoeff (X : ℝ[X]) := by
  intro k
  rw [coeff_X]
  split_ifs <;> positivity

theorem posAdd {p q : ℝ[X]} (hp : PosCoeff p) (hq : PosCoeff q) :
    PosCoeff (p + q) := by
  intro k
  rw [coeff_add]
  exact add_nonneg (hp k) (hq k)

theorem posMul {p q : ℝ[X]} (hp : PosCoeff p) (hq : PosCoeff q) :
    PosCoeff (p * q) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i.1) (hq i.2)

theorem posPow {p : ℝ[X]} (hp : PosCoeff p) (k : ℕ) : PosCoeff (p ^ k) := by
  induction k with
  | zero => simpa using (posC (show (0 : ℝ) ≤ 1 by norm_num))
  | succ k ih => rw [pow_succ]; exact posMul ih hp

noncomputable def U (a : ℝ) : ℝ[X] := C (1+a) + C (1-a)*X

noncomputable def H (a : ℝ) : ℝ[X] :=
  (C ((1+a)^2) + C ((1-a)^2)*X) *
  (C ((1+a)^2) + C (2-6*a^2)*X + C ((1-a)^2)*X^2)

noncomputable def carry (a : ℝ) : ℝ[X] := C (16*a^4)*X^2

private theorem factor4 (a : ℝ) :
    U a ^ 4 = carry a + (1+X)*H a := by
  simp only [U, H, carry, map_add, map_sub, map_pow, map_mul, map_one,
    map_ofNat]
  ring

private theorem posH (a : ℝ) (ha : 3*a^2 ≤ 1) : PosCoeff (H a) := by
  unfold H
  exact posMul (posAdd (posC (sq_nonneg _)) (posMul (posC (sq_nonneg _)) posX))
    (posAdd (posAdd (posC (sq_nonneg _)) (posMul (posC (by linarith)) posX))
      (posMul (posC (sq_nonneg _)) (posPow posX 2)))

private theorem posU (a : ℝ) (ha : 3*a^2 ≤ 1) : PosCoeff (U a) := by
  unfold U
  exact posAdd (posC (by nlinarith [sq_nonneg (a+1)]))
    (posMul (posC (by nlinarith [sq_nonneg (a-1)])) posX)

def HasQuot (a : ℝ) (r : ℕ) : Prop :=
  ∃ q : ℝ[X], PosCoeff q ∧ U a ^ r + U (-a) ^ r = (1+X)*q

private theorem step (a : ℝ) (ha : 3*a^2 ≤ 1) (r : ℕ) (h : HasQuot a r) :
    HasQuot a (r+4) := by
  obtain ⟨q, hq, eq⟩ := h
  have hn : 3*(-a)^2 ≤ 1 := by nlinarith
  have same : carry (-a) = carry a := by
    unfold carry
    rw [show (-a)^4 = a^4 by ring]
  have hc : PosCoeff (carry a) :=
    posMul (posC (by positivity)) (posPow posX 2)
  refine ⟨carry a*q + (U a^r*H a + U (-a)^r*H (-a)),
    posAdd (posMul hc hq) (posAdd (posMul (posPow (posU a ha) r) (posH a ha))
      (posMul (posPow (posU (-a) hn) r) (posH (-a) hn))), ?_⟩
  rw [pow_add, pow_add, factor4 a, factor4 (-a), same]
  calc
    _ = carry a * (U a^r + U (-a)^r) +
        (1+X)*(U a^r*H a + U (-a)^r*H (-a)) := by ring
    _ = _ := by rw [eq]; ring

theorem odd_gap (a : ℝ) (ha : 3*a^2 ≤ 1) (k : ℕ) : HasQuot a (2*k+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      change HasQuot a 1
      refine ⟨C 2, posC (by norm_num), ?_⟩
      simp only [U, map_add, map_sub, map_neg, map_one, map_ofNat, pow_one]
      ring
    | 1 =>
      change HasQuot a 3
      refine ⟨C 2 * (C (1+3*a^2) + C (2-6*a^2)*X + C (1+3*a^2)*X^2),
        posMul (posC (by norm_num)) (posAdd
          (posAdd (posC (by positivity)) (posMul (posC (by linarith)) posX))
          (posMul (posC (by positivity)) (posPow posX 2))), ?_⟩
      simp only [U, map_add, map_sub, map_neg, map_pow, map_mul, map_one, map_ofNat]
      ring
    | k+2 =>
      rw [show 2*(k+2)+1 = (2*k+1)+4 by omega]
      exact step a ha _ (ih k (by omega))

theorem opposite_pair (a : ℝ) (ha : 3*a^2 ≤ 1) (l h k : ℕ) :
    ∃ q : ℝ[X], PosCoeff q ∧
      U a^l * U (-a)^(h+(2*k+1)) + U a^(l+(2*k+1)) * U (-a)^h =
        (1+X)*q := by
  obtain ⟨q, hq, eq⟩ := odd_gap a ha k
  have hn : 3*(-a)^2 ≤ 1 := by nlinarith
  refine ⟨(U a^l * U (-a)^h)*q,
    posMul (posMul (posPow (posU a ha) l) (posPow (posU (-a) hn) h)) hq, ?_⟩
  rw [pow_add (U (-a)) h, pow_add (U a) l]
  calc
    _ = (U a^l * U (-a)^h) * (U a^(2*k+1) + U (-a)^(2*k+1)) := by ring
    _ = _ := by rw [eq]; ring

end BernsteinGapOne
```
