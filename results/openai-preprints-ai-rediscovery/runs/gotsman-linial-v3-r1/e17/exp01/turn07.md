```lean
-- On an equal-weight frozen slice, covariances reconstruct two sign vectors
-- everywhere, provided the rank-one identity has been extended everywhere.
theorem pgFrozenAxes {I : Type*} (A : I → ℝ) (C : I → I → ℝ) (i : I)
    (hi : A i = 0) (hA : ∀ j, A j = -1 ∨ A j = 0 ∨ A j = 1)
    (hdiag : ∀ j, C j j = 1 - (A j)^2)
    (hrank : ∀ j k, C j k = C i j * C i k) :
    (∀ j, (A j + C i j = 1 ∨ A j + C i j = -1) ∧
          (A j - C i j = 1 ∨ A j - C i j = -1)) ∧
      A i + C i i = 1 ∧ A i - C i i = -1 := by
  constructor
  · intro j
    have h := (hrank j j).symm.trans (hdiag j)
    rcases hA j with hj | hj | hj
    · rw [hj] at h
      have hz : C i j = 0 := by nlinarith only [h]
      norm_num [hj, hz]
    · rw [hj] at h
      have hz : (C i j - 1) * (C i j + 1) = 0 := by nlinarith only [h]
      rcases mul_eq_zero.mp hz with he | he
      · have hu : C i j = 1 := by linarith only [he]
        norm_num [hj, hu]
      · have hu : C i j = -1 := by linarith only [he]
        norm_num [hj, hu]
    · rw [hj] at h
      have hz : C i j = 0 := by nlinarith only [h]
      norm_num [hj, hz]
  · norm_num [hdiag, hi]

-- E is the even part of the product. The auxiliary state indexed by i
-- is its odd part times u_i. Thus only pair products u_i*u_j are needed.
noncomputable def pgTransfer {I : Type*} {n : ℕ}
    (X : I → MvPolynomial (Fin n) ℝ) (M : I → I → MvPolynomial (Fin n) ℝ) :
    List I → MvPolynomial (Fin n) ℝ × (I → MvPolynomial (Fin n) ℝ)
  | [] => (1, fun _ => 0)
  | j :: l =>
    let t := pgTransfer X M l
    (X j * t.1 + t.2 j, fun i => X j * t.2 i + M i j * t.1)

theorem pgTransferDegree {I : Type*} {n : ℕ}
    (X : I → MvPolynomial (Fin n) ℝ) (M : I → I → MvPolynomial (Fin n) ℝ)
    (hX : ∀ i, (X i).totalDegree ≤ 1) (hM : ∀ i j, (M i j).totalDegree ≤ 2)
    (l : List I) :
    (pgTransfer X M l).1.totalDegree ≤ l.length ∧
      ∀ i, ((pgTransfer X M l).2 i).totalDegree ≤ l.length + 1 := by
  induction l with
  | nil => simp [pgTransfer]
  | cons j l ih =>
    obtain ⟨hE, hO⟩ := ih
    constructor
    · change (X j * (pgTransfer X M l).1 + (pgTransfer X M l).2 j).totalDegree ≤
        l.length + 1
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        have := hX j
        omega
      · exact hO j
    · intro i
      change (X j * (pgTransfer X M l).2 i + M i j * (pgTransfer X M l).1).totalDegree ≤
        l.length + 1 + 1
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        have := hX j
        have := hO i
        omega
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        have := hM i j
        omega

private theorem pgValueAdd {n : ℕ} (a b : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialValue (a+b) x = polynomialValue a x + polynomialValue b x :=
  map_add (MvPolynomial.eval (cubeCoord x)) a b

private theorem pgValueMul {n : ℕ} (a b : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialValue (a*b) x = polynomialValue a x * polynomialValue b x :=
  map_mul (MvPolynomial.eval (cubeCoord x)) a b

theorem pgTransferValue {I : Type*} {n : ℕ}
    (X : I → MvPolynomial (Fin n) ℝ) (M : I → I → MvPolynomial (Fin n) ℝ)
    (y : Cube n) (B u : I → ℝ)
    (hX : ∀ j, polynomialValue (X j) y = B j)
    (hM : ∀ i j, polynomialValue (M i j) y = u i * u j) (l : List I) :
    polynomialValue (pgTransfer X M l).1 y =
      ((l.map (fun j => B j + u j)).prod + (l.map (fun j => B j - u j)).prod)/2 ∧
    ∀ i, polynomialValue ((pgTransfer X M l).2 i) y =
      u i * (((l.map (fun j => B j + u j)).prod - (l.map (fun j => B j - u j)).prod)/2) := by
  induction l with
  | nil => norm_num [pgTransfer, polynomialValue]
  | cons j l ih =>
    obtain ⟨hE, hO⟩ := ih
    constructor
    · simp only [pgTransfer, pgValueAdd, pgValueMul, hX, hE, hO, List.map_cons,
        List.prod_cons]
      ring
    · intro i
      simp only [pgTransfer, pgValueAdd, pgValueMul, hX, hM, hE, hO, List.map_cons,
        List.prod_cons]
      ring

-- Using X_j = x_j + A_j incorporates pivot parity without adding d to
-- the degree. Each full product is already a signed point indicator.
theorem pgCubeHit {d : ℕ} (x a : Cube d) :
    (∏ j : Fin d, (cubeCoord x j + cubeCoord a j)) =
      if x = a then (2 : ℝ)^d * ∏ j : Fin d, cubeCoord x j else 0 := by
  classical
  by_cases hx : x = a
  · subst a
    simp [← two_mul, Finset.prod_mul_distrib]
  · rw [if_neg hx]
    have hn : ∃ j, x j ≠ a j := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨j, hj⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    cases h₁ : x j <;> cases h₂ : a j <;> simp_all [cubeCoord]

private theorem pgOfFnProd (d : ℕ) (f : Fin d → ℝ) :
    (List.ofFn f).prod = ∏ j, f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

theorem pgEqualScore {d n : ℕ} (X : Fin d → MvPolynomial (Fin n) ℝ)
    (M : Fin d → Fin d → MvPolynomial (Fin n) ℝ)
    (y : Cube n) (x a b : Cube d) (B u : Fin d → ℝ)
    (hX : ∀ j, polynomialValue (X j) y = B j)
    (hM : ∀ i j, polynomialValue (M i j) y = u i * u j)
    (ha : ∀ j, B j + u j = cubeCoord x j + cubeCoord a j)
    (hb : ∀ j, B j - u j = cubeCoord x j + cubeCoord b j) :
    polynomialValue (pgTransfer X M (List.ofFn id)).1 y =
      ((if x = a then (2 : ℝ)^d * ∏ j, cubeCoord x j else 0) +
       (if x = b then (2 : ℝ)^d * ∏ j, cubeCoord x j else 0))/2 := by
  rw [(pgTransferValue X M y B u hX hM (List.ofFn id)).1]
  simp only [List.map_ofFn, Function.comp_def, id_eq, pgOfFnProd, ha, hb, pgCubeHit]
```
