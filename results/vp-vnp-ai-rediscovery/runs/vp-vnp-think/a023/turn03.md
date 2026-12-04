```lean
namespace AffineClause

def bitVal {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

def row {R : Type*} [CommRing R] (ω z a b c : R) : R :=
  let L := fun t => 1 + (ω - 1) * t
  L z * L z * L (z+a) * L (z+b) * L (z+c) *
    L (z+a+b) * L (z+a+c) * L (z+b+c) * L (z+a+b+c)

theorem sum_row {R : Type*} [CommRing R] [CharP R 2]
    (ω : R) (hω : ω ^ 2 + ω = 1) (a b c : Bool) :
    (∑ z : Bool, row ω (bitVal z) (bitVal a) (bitVal b) (bitVal c)) =
      if a || b || c then 1 else 0 := by
  have h3 : ω ^ 3 = 1 := by
    calc
      ω ^ 3 = ω ^ 2 * ω := by ring
      _ = (ω ^ 2 + ω) * ω + ω ^ 2 := by
        rw [add_mul, ← pow_two ω, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 := by rw [hω, one_mul, add_comm, hω]
  have hfalse : 1 + ω ^ 9 = 0 := by
    calc
      1 + ω ^ 9 = 1 + (ω ^ 3) ^ 3 := by ring
      _ = 0 := by rw [h3, one_pow, CharTwo.add_self_eq_zero]
  have htrue : ω ^ 4 + ω ^ 5 = 1 := by
    calc
      _ = ω ^ 3 * ω + ω ^ 3 * ω ^ 2 := by ring
      _ = 1 := by rw [h3, one_mul, one_mul, add_comm, hω]
  have hL : 1 + (ω - 1) = ω := by abel
  cases a <;> cases b <;> cases c <;>
    simp [row, bitVal, CharTwo.add_self_eq_zero, hL] <;>
    first | linear_combination hfalse | linear_combination htrue

theorem weighted_cnf_sum {E J R : Type*} [Fintype E] [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2] (ω : R) (hω : ω ^ 2 + ω = 1)
    (a b c : E → J → Bool) (weight : E → R) :
    (∑ e : E, ∑ z : J → Bool, weight e *
      ∏ j, row ω (bitVal (z j)) (bitVal (a e j)) (bitVal (b e j)) (bitVal (c e j))) =
    ∑ e : E, if ∀ j, (a e j || b e j || c e j) = true then weight e else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = weight e * ∏ j, ∑ z : Bool,
        row ω (bitVal z) (bitVal (a e j)) (bitVal (b e j)) (bitVal (c e j)) := by
      rw [Fintype.prod_sum, Finset.mul_sum]
    _ = weight e * ∏ j, (if a e j || b e j || c e j then (1 : R) else 0) := by
      simp only [sum_row ω hω]
    _ = _ := by
      by_cases h : ∀ j, (a e j || b e j || c e j) = true
      · simp [h]
      · obtain ⟨j, hj⟩ := Classical.not_forall.mp h
        rw [if_neg h]
        apply mul_eq_zero_of_right
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

def lin3 {R : Type*} [CommRing R] (u a b c : R) : R :=
  a + u * b + u ^ 2 * c

/-- The cubic norm realizes a clause with three linear factors and no
auxiliary bits. The identity also holds in polynomial algebras. -/
theorem norm_clause {R : Type*} [CommRing R] [CharP R 2]
    (u : R) (hu : u ^ 3 = u + 1) (a b c : Bool) :
    lin3 u (bitVal a) (bitVal b) (bitVal c) *
      lin3 (u ^ 2) (bitVal a) (bitVal b) (bitVal c) *
      lin3 (u ^ 4) (bitVal a) (bitVal b) (bitVal c) =
      if a || b || c then 1 else 0 := by
  have htwo : (2 : R) = 0 := by
    calc
      (2 : R) = 1 + 1 := by ring
      _ = 0 := CharTwo.add_self_eq_zero _
  have sqAdd (v w : R) : (v + w) ^ 2 = v ^ 2 + w ^ 2 := by
    simp [add_sq, htwo]
  have hbit (x : Bool) : (bitVal x : R) ^ 2 = bitVal x := by
    cases x <;> simp [bitVal]
  have hs (v : R) :
      (lin3 v (bitVal a) (bitVal b) (bitVal c)) ^ 2 =
        lin3 (v ^ 2) (bitVal a) (bitVal b) (bitVal c) := by
    simp only [lin3, sqAdd, mul_pow, hbit]
  have hnorm :
      lin3 u (bitVal a) (bitVal b) (bitVal c) *
        lin3 (u ^ 2) (bitVal a) (bitVal b) (bitVal c) *
        lin3 (u ^ 4) (bitVal a) (bitVal b) (bitVal c) =
        (lin3 u (bitVal a) (bitVal b) (bitVal c)) ^ 7 := by
    simp only [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← hs (u ^ 2), ← hs u]
    ring
  rw [hnorm]
  have h4 : u ^ 4 = u ^ 2 + u := by
    calc
      _ = u * u ^ 3 := by ring
      _ = _ := by rw [hu]; ring
  have h5 : u ^ 5 = 1 + u + u ^ 2 := by
    calc
      _ = u * u ^ 4 := by ring
      _ = u ^ 3 + u ^ 2 := by rw [h4]; ring
      _ = _ := by rw [hu]; ring
  have h6 : u ^ 6 = u ^ 2 + 1 := by
    calc
      _ = (u ^ 3) ^ 2 := by ring
      _ = _ := by rw [hu, sqAdd, one_pow]
  have h7 : u ^ 7 = 1 := by
    calc
      _ = u * u ^ 6 := by ring
      _ = u ^ 3 + u := by rw [h6]; ring
      _ = (u + u) + 1 := by rw [hu]; ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
  have hpow (k : ℕ) : (u ^ k) ^ 7 = 1 := by
    rw [← pow_mul, Nat.mul_comm k 7, pow_mul, h7, one_pow]
  cases a <;> cases b <;> cases c
  · simp [lin3, bitVal]
  · simpa [lin3, bitVal] using hpow 2
  · simpa [lin3, bitVal] using hpow 1
  · simpa [lin3, bitVal, h4, add_comm] using hpow 4
  · simp [lin3, bitVal]
  · simpa [lin3, bitVal, h6, add_comm] using hpow 6
  · simpa [lin3, bitVal, hu, add_comm] using hpow 3
  · simpa [lin3, bitVal, h5, add_comm, add_left_comm, add_assoc] using hpow 5

theorem exists_norm_parameter :
    ∃ u : AlgebraicClosure (ZMod 2), u ^ 3 = u + 1 := by
  let K := AlgebraicClosure (ZMod 2)
  let p : Polynomial K := Polynomial.X ^ 3 - (Polynomial.X + 1)
  have hn : p.natDegree = 3 := by
    dsimp [p]
    compute_degree!
  have hp : p ≠ 0 := by
    intro hz
    simp [hz] at hn
  obtain ⟨u, hu⟩ : ∃ u : K, p.IsRoot u := by
    apply IsAlgClosed.exists_root
    all_goals norm_num [Polynomial.degree_eq_natDegree hp, hn, hp]
  refine ⟨u, sub_eq_zero.mp ?_⟩
  simpa [Polynomial.IsRoot, p] using hu

end AffineClause
```
