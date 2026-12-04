```lean
noncomputable def drPoint {d : ℕ} (x a : Cube d) : ℝ := by
  classical
  exact if x = a then ∏ j, cubeCoord x j else 0

private theorem drPointProduct {d : ℕ} (x a : Cube d) :
    (∏ j, (cubeCoord x j + cubeCoord a j)/2) = drPoint x a := by
  classical
  by_cases h : x = a
  · subst a
    unfold drPoint
    rw [if_pos rfl]
    exact Finset.prod_congr rfl fun j _ => by ring
  · unfold drPoint
    rw [if_neg h]
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ a j := by
      by_contra! he
      exact h (funext he)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    cases hx : x j <;> cases ha : a j <;> simp_all [cubeCoord]

private theorem drParitySquare {d : ℕ} (x : Cube d) :
    (∏ j, cubeCoord x j)^2 = 1 := by
  have he (j : Fin d) : (cubeCoord x j)^2 = 1 := by
    cases hx : x j <;> norm_num [cubeCoord, hx]
  rw [Finset.prod_pow]
  simp [he]

theorem drSliceLoss {d : ℕ} (a b : Cube d) (hab : a ≠ b) (u v : ℝ) :
    (∑ x, (drPoint x a * u + drPoint x b * v)^2) = u^2 + v^2 := by
  classical
  have he (x : Cube d) : (drPoint x a * u + drPoint x b * v)^2 =
      (if x = a then u^2 else 0) + (if x = b then v^2 else 0) := by
    by_cases ha : x = a
    · subst x
      simp [drPoint, hab, mul_pow, drParitySquare]
    · by_cases hb : x = b
      · subst x
        simp [drPoint, ha, mul_pow, drParitySquare]
      · simp [drPoint, ha, hb]
  simp_rw [he]
  simp [Finset.sum_add_distrib]

private theorem drProdDegree {d n : ℕ} (H : Fin d → MvPolynomial (Fin n) ℝ)
    (hH : ∀ j, (H j).totalDegree ≤ 1) (S : Finset (Fin d)) :
    (∏ j ∈ S, H j).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have := hH j
    omega

private theorem drEvalAdd {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialValue (p+q) x = polynomialValue p x + polynomialValue q x :=
  map_add (MvPolynomial.eval (cubeCoord x)) p q

private theorem drEvalMul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    polynomialValue (p*q) x = polynomialValue p x * polynomialValue q x :=
  map_mul (MvPolynomial.eval (cubeCoord x)) p q

-- Lift *approximants* of the two scalar branch signs, rather than taking
-- tails of pivot slices of the decoder. The graph points may move with y.
-- The degree shift is only d and disjointness gives exact squared error.
theorem drGraphApprox {m d n r : ℕ} (e : (Cube m × Cube d) ≃ Cube n)
    (a : Bool → Cube m → Cube d) (hab : ∀ y, a true y ≠ a false y)
    (H : Bool → Fin d → MvPolynomial (Fin n) ℝ)
    (hD : ∀ s j, (H s j).totalDegree ≤ 1)
    (hH : ∀ s j y x, polynomialValue (H s j) (e (y,x)) =
      (cubeCoord x j + cubeCoord (a s y) j)/2)
    (v w : Bool → Cube m → ℝ) (B : Bool → MvPolynomial (Fin n) ℝ)
    (hB : ∀ s, (B s).totalDegree ≤ r)
    (hw : ∀ s y x, polynomialValue (B s) (e (y,x)) = w s y)
    (f : Cube n → ℝ)
    (hf : ∀ y x, f (e (y,x)) =
      drPoint x (a true y) * v true y + drPoint x (a false y) * v false y) :
    ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ d+r ∧
      (∑ z, (f z - polynomialValue q z)^2) =
      ∑ y, ((v true y - w true y)^2 + (v false y - w false y)^2) := by
  classical
  let T (s : Bool) := (∏ j, H s j) * B s
  have ht (s : Bool) : (T s).totalDegree ≤ d+r := by
    apply (MvPolynomial.totalDegree_mul _ _).trans
    exact Nat.add_le_add (by simpa using drProdDegree (H s) (hD s) Finset.univ) (hB s)
  have he (s : Bool) (y : Cube m) (x : Cube d) :
      polynomialValue (∏ j, H s j) (e (y,x)) = drPoint x (a s y) := by
    change MvPolynomial.eval _ (∏ j, H s j) = _
    rw [map_prod]
    change (∏ j, polynomialValue (H s j) (e (y,x))) = _
    simpa only [hH] using drPointProduct x (a s y)
  have hval (s : Bool) (y : Cube m) (x : Cube d) :
      polynomialValue (T s) (e (y,x)) = drPoint x (a s y) * w s y := by
    rw [T, drEvalMul, he, hw]
  refine ⟨T true + T false,
    (MvPolynomial.totalDegree_add _ _).trans (max_le (ht true) (ht false)), ?_⟩
  rw [← e.sum_comp (fun z => (f z - polynomialValue (T true + T false) z)^2),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ x, (drPoint x (a true y) * (v true y - w true y) +
          drPoint x (a false y) * (v false y - w false y))^2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hf, drEvalAdd, hval, hval]
      ring
    _ = _ := drSliceLoss _ _ (hab y) _ _
```
