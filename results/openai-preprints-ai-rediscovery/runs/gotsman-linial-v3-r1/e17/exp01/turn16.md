```lean
-- The two decoded graphs may share moving affine coordinates. Write their
-- factors as X_j ± c_j: on shared coordinates c_j=0, and on separating
-- coordinates c_j is a constant sign. The weighted score has degree d,
-- not d+1, even when its mixing parameter A is affine and nonconstant.
noncomputable def mxTransfer {I : Type*} {n : ℕ}
    (X : I → MvPolynomial (Fin n) ℝ) (c : I → ℝ)
    (A : MvPolynomial (Fin n) ℝ) :
    List I → MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ
  | [] => (1, A)
  | j :: l =>
    let t := mxTransfer X c A l
    (X j * t.1 + MvPolynomial.C (c j) * t.2,
     X j * t.2 + MvPolynomial.C (c j) * t.1)

theorem mxDegree {I : Type*} {n : ℕ}
    (X : I → MvPolynomial (Fin n) ℝ) (c : I → ℝ)
    (A : MvPolynomial (Fin n) ℝ) (hA : A.totalDegree ≤ 1)
    (hX : ∀ j, (X j).totalDegree ≤ 1) (l : List I) :
    (mxTransfer X c A l).1.totalDegree ≤ l.length ∧
    (mxTransfer X c A l).2.totalDegree ≤ l.length + 1 := by
  induction l with
  | nil => simpa [mxTransfer] using hA
  | cons j l ih =>
    let U := (mxTransfer X c A l).1
    let V := (mxTransfer X c A l).2
    have hu : U.totalDegree ≤ l.length := ih.1
    have hv : V.totalDegree ≤ l.length+1 := ih.2
    have bound (p q : MvPolynomial (Fin n) ℝ) (D E : ℕ)
        (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ E) :
        (X j * p + MvPolynomial.C (c j) * q).totalDegree ≤ max (1+D) E := by
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le_max
      · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hX j) hp)
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        simpa using hq
    constructor
    · exact (bound U V _ _ hu hv).trans (by simp [Nat.add_comm])
    · exact (bound V U _ _ hv hu).trans (by simp only [List.length_cons]; omega)

private theorem mxEvalAdd {n : ℕ} (a b : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialValue (a+b) x = polynomialValue a x + polynomialValue b x :=
  map_add (MvPolynomial.eval (cubeCoord x)) a b

private theorem mxEvalMul {n : ℕ} (a b : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialValue (a*b) x = polynomialValue a x * polynomialValue b x :=
  map_mul (MvPolynomial.eval (cubeCoord x)) a b

private theorem mxEvalC {n : ℕ} (v : ℝ) (x : Cube n) :
    polynomialValue (MvPolynomial.C v) x = v := by simp [polynomialValue]

theorem mxValue {I : Type*} {n : ℕ}
    (X : I → MvPolynomial (Fin n) ℝ) (c : I → ℝ)
    (A : MvPolynomial (Fin n) ℝ) (x : Cube n) (l : List I) :
    let a := polynomialValue A x
    let P := (l.map (fun j => polynomialValue (X j) x + c j)).prod
    let N := (l.map (fun j => polynomialValue (X j) x - c j)).prod
    polynomialValue (mxTransfer X c A l).1 x = ((1+a)*P + (1-a)*N)/2 ∧
    polynomialValue (mxTransfer X c A l).2 x = ((1+a)*P - (1-a)*N)/2 := by
  induction l with
  | nil =>
    simp only [mxTransfer, List.map_nil, List.prod_nil, mul_one]
    have he : polynomialValue (1 : MvPolynomial (Fin n) ℝ) x = 1 := by
      simp [polynomialValue]
    rw [he]
    constructor <;> ring
  | cons j l ih =>
    obtain ⟨hu,hv⟩ := ih
    constructor <;>
      simp only [mxTransfer, mxEvalAdd, mxEvalMul, mxEvalC, hu, hv,
        List.map_cons, List.prod_cons] <;> ring

private theorem mxSignedPoint {d : ℕ} (x a : Cube d) :
    (∏ j : Fin d, (cubeCoord x j + cubeCoord a j)) =
      if x = a then (2 : ℝ)^d * ∏ j : Fin d, cubeCoord x j else 0 := by
  classical
  by_cases hx : x = a
  · subst a
    simp [← two_mul, Finset.prod_mul_distrib]
  · rw [if_neg hx]
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ a j := by
      by_contra! h
      exact hx (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    cases h₁ : x j <;> cases h₂ : a j <;> simp_all [cubeCoord]

private theorem mxProdOfFn (d : ℕ) (f : Fin d → ℝ) :
    (List.ofFn f).prod = ∏ j, f j := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

-- c₀ is the top pivot coefficient. This constructs one global polynomial
-- for the values, with the pivot parity already included in the indicators.
theorem mxDecodedScore {d n : ℕ} (X : Fin d → MvPolynomial (Fin n) ℝ)
    (b : Fin d → ℝ) (A : MvPolynomial (Fin n) ℝ) (c₀ : ℝ)
    (hA : A.totalDegree ≤ 1) (hX : ∀ j, (X j).totalDegree ≤ 1)
    (z plus minus : Cube n → Cube d)
    (hp : ∀ y j, polynomialValue (X j) y + b j = cubeCoord (z y) j + cubeCoord (plus y) j)
    (hm : ∀ y j, polynomialValue (X j) y - b j = cubeCoord (z y) j + cubeCoord (minus y) j) :
    ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ d ∧ ∀ y,
      polynomialValue q y = c₀ *
        (((1 + polynomialValue A y) *
          (if z y = plus y then (2 : ℝ)^d * ∏ j, cubeCoord (z y) j else 0) +
          (1 - polynomialValue A y) *
          (if z y = minus y then (2 : ℝ)^d * ∏ j, cubeCoord (z y) j else 0))/2) := by
  let l : List (Fin d) := List.ofFn id
  refine ⟨MvPolynomial.C c₀ * (mxTransfer X b A l).1, ?_, ?_⟩
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    simpa [l] using (mxDegree X b A hA hX l).1
  · intro y
    rw [mxEvalMul, mxEvalC, (mxValue X b A y l).1]
    simp only [l, List.map_ofFn, Function.comp_def, id_eq, mxProdOfFn, hp, hm, mxSignedPoint]

-- No mean-two hypothesis is needed here. Once the score is correct on
-- singletons as well as doubletons, only E[(s-2)₊] enters the budget.
theorem mxExcessCost {Y : Type*} [Fintype Y] (s : Y → ℕ) (R : Y → ℝ)
    (hsmall : ∀ y, s y ≤ 2 → R y ≤ 0) (hcap : ∀ y, R y ≤ (s y : ℝ)+2) :
    (∑ y, R y) ≤ 5 * ∑ y, max ((s y : ℝ)-2) 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  by_cases h : s y ≤ 2
  · exact (hsmall y h).trans (mul_nonneg (by norm_num) (le_max_right _ _))
  · have hs : (3 : ℝ) ≤ s y := by exact_mod_cast (show 3 ≤ s y by omega)
    rw [max_eq_left (by linarith : 0 ≤ (s y : ℝ)-2)]
    linarith only [hs,hcap y]

theorem mxExcessRigidity {Y : Type*} [Fintype Y] (s : Y → ℕ) (R : Y → ℝ)
    (hsmall : ∀ y, s y ≤ 2 → R y ≤ 0) (hcap : ∀ y, R y ≤ (s y : ℝ)+2)
    (hfloor : (∃ y, 0 < R y) → (Fintype.card Y : ℝ) ≤ ∑ y, R y)
    (hτ : 5 * (∑ y, max ((s y : ℝ)-2) 0) < (Fintype.card Y : ℝ)) :
    ∀ y, R y ≤ 0 := by
  intro y
  by_contra! hy
  exact (not_lt_of_ge ((hfloor ⟨y,hy⟩).trans (mxExcessCost s R hsmall hcap))) hτ
```
