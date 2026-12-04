```lean
private noncomputable def qtUnit (i : Fin 4) : Fin 4 →₀ ℕ := Finsupp.single i 1

private noncomputable def qtExp : Fin 8 → (Fin 4 →₀ ℕ) :=
  ![qtUnit 0, qtUnit 1, qtUnit 0 + qtUnit 1, qtUnit 2,
    qtUnit 0 + qtUnit 2, qtUnit 1 + qtUnit 2, qtUnit 3, qtUnit 1 + qtUnit 3]

private def qtCoef : Fin 8 → ℤ := ![-1, 1, 2, -1, 1, 2, 3, -3]

noncomputable def qtP : MvPolynomial (Fin 4) ℝ :=
  ∑ t : Fin 8, MvPolynomial.monomial (qtExp t) (qtCoef t : ℝ)

private theorem qtPairSize (i j : Fin 4) :
    (qtUnit i + qtUnit j).sum (fun _ e => e) = 2 := by
  rw [Finsupp.sum_add_index (by simp) (by simp)]
  simp [qtUnit, Finsupp.sum_single_index]

theorem qtAdmissible : IsMultilinear qtP ∧ qtP.totalDegree ≤ 2 := by
  classical
  have he : ∀ (t : Fin 8) (i : Fin 4), qtExp t i ≤ 1 := by
    intro t i
    fin_cases t <;> fin_cases i <;> norm_num [qtExp, qtUnit, Finsupp.single_apply]
  have hs : ∀ t : Fin 8, (qtExp t).sum (fun _ e => e) ≤ 2 := by
    intro t
    fin_cases t <;> first
      | exact (qtPairSize _ _).le
      | simp [qtExp, qtUnit, Finsupp.sum_single_index]
  have hc : ∀ t : Fin 8, (qtCoef t : ℝ) ≠ 0 := by
    intro t
    fin_cases t <;> norm_num [qtCoef]
  let term (t : Fin 8) : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.monomial (qtExp t) (qtCoef t : ℝ)
  have ht (t : Fin 8) : IsMultilinear (term t) ∧ (term t).totalDegree ≤ 2 := by
    constructor
    · intro m hm i
      have hm' : m ∈ ({qtExp t} : Finset (Fin 4 →₀ ℕ)) :=
        MvPolynomial.support_monomial_subset hm
      simpa only [Finset.mem_singleton.mp hm'] using he t i
    · dsimp only [term]
      rw [MvPolynomial.totalDegree_monomial _ (hc t)]
      exact hs t
  have hsum (S : Finset (Fin 8)) :
      IsMultilinear (∑ t ∈ S, term t) ∧ (∑ t ∈ S, term t).totalDegree ≤ 2 := by
    induction S using Finset.induction_on with
    | empty => simp [IsMultilinear]
    | @insert t S h ih =>
      rw [Finset.sum_insert h]
      constructor
      · intro m hm i
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with ha | hb
        · exact (ht t).1 m ha i
        · exact ih.1 m hb i
      · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (ht t).2 ih.2)
  exact hsum Finset.univ

private theorem qtOneEval (v : Fin 4 → ℝ) (i : Fin 4) :
    (qtUnit i).prod (fun k e => v k ^ e) = v i := by
  simp [qtUnit, Finsupp.prod_single_index]

private theorem qtPairEval (v : Fin 4 → ℝ) (i j : Fin 4) :
    (qtUnit i + qtUnit j).prod (fun k e => v k ^ e) = v i * v j := by
  rw [Finsupp.prod_add_index (by simp) (by intros; apply pow_add)]
  rw [qtOneEval, qtOneEval]

def qtSign (b : Bool) : ℤ := if b then 1 else -1

def qtFormula (a b u v : ℤ) : ℤ :=
  -a + b + 2*a*b - u + a*u + 2*b*u + 3*v - 3*b*v

def qtScore (x : Cube 4) : ℤ :=
  qtFormula (qtSign (x 0)) (qtSign (x 1)) (qtSign (x 2)) (qtSign (x 3))

theorem qtValue (x : Cube 4) : polynomialValue qtP x = (qtScore x : ℝ) := by
  let v := cubeCoord x
  have he (t : Fin 8) : (qtExp t).prod (fun k e => v k ^ e) =
      (![v 0, v 1, v 0 * v 1, v 2, v 0 * v 2, v 1 * v 2, v 3, v 1 * v 3] :
        Fin 8 → ℝ) t := by
    fin_cases t <;> first | exact qtOneEval v _ | exact qtPairEval v _ _
  have cv (i : Fin 4) : v i = (qtSign (x i) : ℝ) := by
    cases h : x i <;> simp [v, cubeCoord, qtSign, h]
  change (MvPolynomial.eval v) qtP = _
  simp only [qtP, map_sum, MvPolynomial.eval_monomial, he]
  simp [Fin.sum_univ_succ, qtCoef, qtScore, qtFormula, cv] <;> ring

def qtPoint (x y : Bool × Bool) : Cube 4 := ![x.1, x.2, y.1, y.2]

def qtFiber (y : Bool × Bool) : Finset (Bool × Bool) :=
  Finset.univ.filter fun x => qtScore (qtPoint x y) ≠ 0

theorem qtFiberExact (x y : Bool × Bool) :
    x ∈ qtFiber y ↔ polynomialValue qtP (qtPoint x y) ≠ 0 := by
  rw [qtValue]
  simp [qtFiber]

def qtMiss (y : Bool × Bool) : Finset (Bool × Bool) :=
  (qtFiber y).filter fun x => x ≠ (false,false) ∧ x ≠ (true,y.1)

theorem qtPivot :
    ∀ y : Bool × Bool, (∑ x : Bool × Bool,
      qtSign x.1 * qtSign x.2 * qtScore (qtPoint x y)) = 8 := by decide

theorem qtQuarterSharp :
    (∑ y, (qtFiber y).card) = 8 ∧
    (∀ y : Bool × Bool, (qtFiber y).card =
      if y.2 then 2 else if y.1 then 3 else 1) ∧
    (∑ y, (qtMiss y).card) = 1 ∧
    (∀ y : Bool × Bool, ∀ x : Bool × Bool, x ∈ qtMiss y ↔
      y = (true,false) ∧ x = (true,false)) := by decide
```
