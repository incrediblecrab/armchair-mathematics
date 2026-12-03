import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


section CubicScreen

set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure CubicBias where
  e : ℤ
  a : ℤ
  b : ℤ
  c : ℤ

def cubicProfile (e h s r : ℕ) : CubicBias :=
  let E : ℤ := e
  let H : ℤ := h
  let A := (1 - 2*E) * (s : ℤ)
  let B := (2*H - 1) * (r : ℤ)
  ⟨E, A, 3*(H-E) - 2*A - B, A+B - 2*(H-E)⟩

def CubicBias.layers (m : CubicBias) (n : ℕ) : Bool :=
  (List.range (n+1)).all fun k =>
    let z := m.e * (Nat.choose n k : ℤ) +
      (if 1 ≤ k then m.a * (Nat.choose (n-1) (k-1) : ℤ) else 0) +
      (if 2 ≤ k then m.b * (Nat.choose (n-2) (k-2) : ℤ) else 0) +
      (if 3 ≤ k then m.c * (Nat.choose (n-3) (k-3) : ℤ) else 0)
    decide (0 ≤ z ∧ z ≤ (Nat.choose n k : ℤ))

theorem cubic_seven_sensitive_excluded :
    ∀ (h : Fin 2) (r : Fin 8), (cubicProfile 0 h 7 r).layers 7 = false := by
  decide +kernel

def CubicBias.deg (m : CubicBias) : ℤ :=
  if m.c ≠ 0 then 3 else if m.b ≠ 0 then 2 else if m.a ≠ 0 then 1 else 0

noncomputable def CubicBias.value (m : CubicBias) (p : ℝ) : ℝ :=
  m.e + (m.a : ℝ)*p + (m.b : ℝ)*p^2 + (m.c : ℝ)*p^3

noncomputable def CubicBias.slope (m : CubicBias) (p : ℝ) : ℝ :=
  m.a + 2*(m.b : ℝ)*p + 3*(m.c : ℝ)*p^2

private def ccAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x+y) :: ccAdd xs ys

private def ccScale (z : ℤ) (xs : List ℤ) : List ℤ := xs.map (fun x => z*x)

private def ccMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => ccAdd (ccScale x ys) (0 :: ccMul xs ys)

private def ccPow (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n+1 => ccMul xs (ccPow xs n)

private noncomputable def ccEval (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: xs => (a : ℝ) + t * ccEval t xs

private theorem ccEvalAdd (t : ℝ) (xs ys : List ℤ) :
    ccEval t (ccAdd xs ys) = ccEval t xs + ccEval t ys := by
  induction xs generalizing ys with
  | nil => simp [ccAdd, ccEval]
  | cons x xs ih =>
    cases ys with
    | nil => simp [ccAdd, ccEval]
    | cons y ys => simp only [ccAdd, ccEval, Int.cast_add, ih] <;> ring

private theorem ccEvalScale (t : ℝ) (z : ℤ) (xs : List ℤ) :
    ccEval t (ccScale z xs) = (z : ℝ) * ccEval t xs := by
  induction xs with
  | nil => simp [ccScale, ccEval]
  | cons x xs ih =>
    change ((z*x : ℤ) : ℝ) + t * ccEval t (ccScale z xs) =
      (z : ℝ) * ((x : ℝ) + t * ccEval t xs)
    rw [Int.cast_mul, ih]
    ring

private theorem ccEvalMul (t : ℝ) (xs ys : List ℤ) :
    ccEval t (ccMul xs ys) = ccEval t xs * ccEval t ys := by
  induction xs with
  | nil => simp [ccMul, ccEval]
  | cons x xs ih =>
    simp only [ccMul, ccEvalAdd, ccEvalScale, ccEval, Int.cast_zero, zero_add, ih] <;> ring

private theorem ccEvalPow (t : ℝ) (xs : List ℤ) (n : ℕ) :
    ccEval t (ccPow xs n) = ccEval t xs ^ n := by
  induction n with
  | zero => simp [ccPow, ccEval]
  | succ n ih => simp only [ccPow, ccEvalMul, ih, pow_succ] <;> ring

private theorem ccEvalNN (t : ℝ) (ht : 0 ≤ t) (xs : List ℤ)
    (h : xs.all (fun z => decide (0 ≤ z)) = true) : 0 ≤ ccEval t xs := by
  induction xs with
  | nil => simp [ccEval]
  | cons x xs ih =>
    have hh : 0 ≤ x ∧ xs.all (fun z => decide (0 ≤ z)) = true := by
      simpa [List.all_cons] using h
    change 0 ≤ (x : ℝ) + t * ccEval t xs
    exact add_nonneg (by exact_mod_cast hh.1) (mul_nonneg ht (ih hh.2))

private def ccDisc {R : Type} (add mul : R → R → R)
    (sc : ℤ → R → R) (pw : R → ℕ → R) (m : CubicBias) (E N : R) : R :=
  let g := add (sc m.e (pw E 3)) (add (sc m.a (mul N (pw E 2)))
    (add (sc m.b (mul (pw N 2) E)) (sc m.c (pw N 3))))
  let d := add (sc m.a (pw E 2))
    (add (sc (2*m.b) (mul N E)) (sc (3*m.c) (pw N 2)))
  let gv := mul g (add (pw E 3) (sc (-1) g))
  let nv := mul N (add E (sc (-1) N))
  add (sc (m.deg^2) (pw gv 3))
    (sc (-1) (mul (pw d 4) (mul (pw nv 3) (pw E 4))))

private def ccCert (m : CubicBias) (j : Fin 4) : List ℤ :=
  ccDisc ccAdd ccMul ccScale ccPow m [4,4] [(j.val : ℤ), (j.val : ℤ)+1]

private theorem ccFinite :
    ∀ (e h : Fin 2) (s r : Fin 7), (cubicProfile e h s r).layers 12 = true →
      ∀ j : Fin 4, (ccCert (cubicProfile e h s r) j).all (fun z => decide (0 ≤ z)) = true := by
  decide +kernel

private noncomputable def ccReal (m : CubicBias) (E N : ℝ) : ℝ :=
  ccDisc (· + ·) (· * ·) (fun z x => (z : ℝ)*x) (· ^ ·) m E N

private theorem ccEvalDisc (t : ℝ) (m : CubicBias) (E N : List ℤ) :
    ccEval t (ccDisc ccAdd ccMul ccScale ccPow m E N) =
      ccReal m (ccEval t E) (ccEval t N) := by
  simp only [ccReal, ccDisc, ccEvalAdd, ccEvalMul, ccEvalScale, ccEvalPow]

private theorem ccFactor (m : CubicBias) (E p : ℝ) :
    ccReal m E (p*E) = E^18 * ((m.deg : ℝ)^2 * (m.value p * (1-m.value p))^3 -
      m.slope p ^ 4 * (p*(1-p))^3) := by
  have hg : (m.e : ℝ)*E^3 + ((m.a : ℝ)*((p*E)*E^2) +
      ((m.b : ℝ)*((p*E)^2*E) + (m.c : ℝ)*(p*E)^3)) = m.value p * E^3 := by
    unfold CubicBias.value
    ring
  have hd : (m.a : ℝ)*E^2 + (((2*m.b : ℤ) : ℝ)*((p*E)*E) +
      ((3*m.c : ℤ) : ℝ)*(p*E)^2) = m.slope p * E^2 := by
    unfold CubicBias.slope
    push_cast
    ring
  simp only [ccReal, ccDisc, hg, hd] <;> push_cast <;> ring

theorem cubic_bias_weight_bound (e h : Fin 2) (s r : Fin 7)
    (hk : (cubicProfile e h s r).layers 12 = true) (p : ℝ) (hp : 0 ≤ p) (hp' : p < 1) :
    (cubicProfile e h s r).slope p ^ 4 * (p*(1-p))^3 ≤
      ((cubicProfile e h s r).deg : ℝ)^2 *
        ((cubicProfile e h s r).value p * (1-(cubicProfile e h s r).value p))^3 := by
  obtain ⟨j, hj, hj'⟩ : ∃ j : Fin 4, (j.val : ℝ) ≤ 4*p ∧ 4*p < (j.val : ℝ)+1 := by
    by_cases h₁ : 4*p < 1
    · exact ⟨0, by norm_num <;> linarith, by norm_num <;> linarith⟩
    by_cases h₂ : 4*p < 2
    · exact ⟨1, by norm_num <;> linarith, by norm_num <;> linarith⟩
    by_cases h₃ : 4*p < 3
    · exact ⟨2, by norm_num <;> linarith, by norm_num <;> linarith⟩
    exact ⟨3, by norm_num <;> linarith, by norm_num <;> linarith⟩
  let I : ℝ := j.val
  let t := (4*p-I)/(I+1-4*p)
  have hden : 0 < I+1-4*p := sub_pos.mpr hj'
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hj) hden.le
  have hsub : I+(I+1)*t = p*(4*(1+t)) := by
    dsimp only [t]
    field_simp [ne_of_gt hden] <;> ring
  have hn := ccEvalNN t ht _ (ccFinite e h s r hk j)
  have hE0 : ccEval t [4,4] = 4*(1+t) := by simp [ccEval] <;> ring
  have hN0 : ccEval t [(j.val : ℤ), (j.val : ℤ)+1] = I+(I+1)*t := by
    simp [ccEval, I] <;> ring
  rw [ccCert, ccEvalDisc, hE0, hN0, hsub, ccFactor] at hn
  have he : 0 < 4*(1+t) := by linarith
  exact le_of_not_gt (fun hbad =>
    (not_lt_of_ge hn) (mul_neg_of_pos_of_neg (pow_pos he 18) (sub_neg.mpr hbad)))

end CubicScreen



end Problem
