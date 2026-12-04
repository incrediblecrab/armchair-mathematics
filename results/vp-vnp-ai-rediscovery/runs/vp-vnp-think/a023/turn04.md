```lean
namespace BinaryAffine

def bit {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

def simplex7 {R : Type*} [CommRing R] (t a b c : R) : R :=
  (t + a) * (t + b) * (t + c) * (t + (a + b)) *
    (t + (a + c)) * (t + (b + c)) * (t + (a + b + c))

private theorem simplex7_bits {R : Type*} [CommRing R] [CharP R 2]
    (t : R) (a b c : Bool) :
    simplex7 t (bit a) (bit b) (bit c) =
      t ^ 3 * (t ^ 4 + bit (a || b || c)) := by
  have htwo : (2 : R) = 0 := by
    calc
      (2 : R) = 1 + 1 := by ring
      _ = 0 := CharTwo.add_self_eq_zero _
  have hs (v : R) : (v + 1) ^ 2 = v ^ 2 + 1 := by
    simp [add_sq, htwo]
  have h4 : (t + 1) ^ 4 = t ^ 4 + 1 := by
    calc
      _ = ((t + 1) ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 + 1 := by rw [hs t, hs (t ^ 2)]
      _ = _ := by ring
  cases a <;> cases b <;> cases c <;>
    simp [simplex7, bit, CharTwo.add_self_eq_zero] <;>
    (try rw [← h4]) <;> ring

/-- Weighted 3-CNF summation requires neither an extension of `ZMod 2` nor
auxiliary witness bits to encode in an affine-product sum. For bit literals
or their negations, the seven displayed factors per clause are affine over
the prime field. A false clause contributes `X^7`; a true one contributes
`X^3 + X^7`. Thus a single coefficient selects exactly the satisfying rows. -/
theorem weighted_cnf_coeff {E J R : Type*} [Fintype E] [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2]
    (a b c : E → J → Bool) (wt : E → R) :
    (∑ e : E, Polynomial.C (wt e) * ∏ j,
      simplex7 (Polynomial.X : Polynomial R)
        (bit (a e j)) (bit (b e j)) (bit (c e j)))).coeff (3 * Fintype.card J) =
      ∑ e : E, if ∀ j, (a e j || b e j || c e j) = true then wt e else 0 := by
  classical
  let k := 3 * Fintype.card J
  let B (v : Bool) : Polynomial R := Polynomial.X ^ 4 + bit v
  let g (e : E) : Polynomial R :=
    Polynomial.C (wt e) * ∏ j, B (a e j || b e j || c e j)
  have hfac :
      (∑ e : E, Polynomial.C (wt e) * ∏ j,
        simplex7 (Polynomial.X : Polynomial R)
          (bit (a e j)) (bit (b e j)) (bit (c e j)))) =
        Polynomial.X ^ k * ∑ e, g e := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [simplex7_bits, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← pow_mul, k, g, B] <;> ac_rfl
  have hshift (p : Polynomial R) (n : ℕ) :
      (Polynomial.X ^ n * p).coeff n = p.coeff 0 := by
    first
    | simpa [Polynomial.coeff_X_pow_mul']
    | simpa [mul_comm (Polynomial.X ^ n) p, Polynomial.coeff_mul_X_pow']
    | rw [Polynomial.coeff_mul, Finset.sum_eq_single (n, 0)]
      · simp
      · rintro ⟨i, j⟩ hij hne
        have hsum : i + j = n := Finset.mem_antidiagonal.mp hij
        have hi : i ≠ n := by
          intro h
          have hj : j = 0 := by omega
          exact hne (Prod.ext h hj)
        simp [Polynomial.coeff_X_pow, hi, Ne.symm hi]
      · simp
  rw [hfac, hshift]
  let ev : Polynomial R →+* R := Polynomial.evalRingHom (0 : R)
  have hconst (p : Polynomial R) : p.coeff 0 = ev p := by
    first | exact (Polynomial.eval_zero p).symm | simp [ev]
  have hB (v : Bool) : ev (B v) = (bit v : R) := by
    cases v <;> simp [ev, B, bit]
  have hC (v : R) : ev (Polynomial.C v) = v := by simp [ev]
  rw [hconst, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [g, map_mul, map_prod, hB, hC]
  by_cases h : ∀ j, (a e j || b e j || c e j) = true
  · simp [bit, h]
  · obtain ⟨j, hj⟩ := Classical.not_forall.mp h
    rw [if_neg h]
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bit, hj])

end BinaryAffine
```
