```lean
abbrev mxLit := Fin 4 × Bool

def mxRead (l : mxLit) (y : Cube 3) : Bool :=
  xor l.2 ((![false, y 0, y 1, y 2] : Fin 4 → Bool) l.1)

def mxSelector (y : Cube 3) : Bool := if y 0 then y 1 else y 2

def mxHit (a b : Bool) (y : Cube 3) : Bool :=
  (a == b) == mxSelector y

def mxPoint (a b : Bool) (y : Cube 3) : Cube 5 := ![a, b, y 0, y 1, y 2]

private noncomputable def mxUnit (i : Fin 5) : Fin 5 →₀ ℕ := Finsupp.single i 1

private noncomputable def mxExp : Fin 5 → (Fin 5 →₀ ℕ) :=
  ![mxUnit 0 + mxUnit 1, mxUnit 3, mxUnit 4,
    mxUnit 2 + mxUnit 3, mxUnit 2 + mxUnit 4]

private def mxCoef : Fin 5 → ℤ := ![2, 1, 1, 1, -1]

noncomputable def mxP : MvPolynomial (Fin 5) ℝ :=
  ∑ t : Fin 5, MvPolynomial.monomial (mxExp t) (mxCoef t : ℝ)

private theorem mxPairSize (i j : Fin 5) :
    (mxUnit i + mxUnit j).sum (fun _ e => e) = 2 := by
  rw [Finsupp.sum_add_index (by simp) (by simp)]
  simp [mxUnit, Finsupp.sum_single_index]

theorem mxAdmissible : IsMultilinear mxP ∧ mxP.totalDegree ≤ 2 := by
  classical
  have he : ∀ t i : Fin 5, mxExp t i ≤ 1 := by
    intro t i
    fin_cases t <;> fin_cases i <;> norm_num [mxExp, mxUnit, Finsupp.single_apply]
  have hs : ∀ t : Fin 5, (mxExp t).sum (fun _ e => e) ≤ 2 := by
    intro t
    fin_cases t <;> first
      | exact (mxPairSize _ _).le
      | simp [mxExp, mxUnit, Finsupp.sum_single_index]
  have hc : ∀ t : Fin 5, (mxCoef t : ℝ) ≠ 0 := by
    intro t
    fin_cases t <;> norm_num [mxCoef]
  let term (t : Fin 5) : MvPolynomial (Fin 5) ℝ :=
    MvPolynomial.monomial (mxExp t) (mxCoef t : ℝ)
  have ht (t : Fin 5) : IsMultilinear (term t) ∧ (term t).totalDegree ≤ 2 := by
    constructor
    · intro m hm i
      have hm' : m ∈ ({mxExp t} : Finset (Fin 5 →₀ ℕ)) :=
        MvPolynomial.support_monomial_subset hm
      simpa only [Finset.mem_singleton.mp hm'] using he t i
    · dsimp only [term]
      rw [MvPolynomial.totalDegree_monomial _ (hc t)]
      exact hs t
  have hsum (S : Finset (Fin 5)) :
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

private theorem mxOneEval (v : Fin 5 → ℝ) (i : Fin 5) :
    (mxUnit i).prod (fun k e => v k ^ e) = v i := by
  simp [mxUnit, Finsupp.prod_single_index]

private theorem mxPairEval (v : Fin 5 → ℝ) (i j : Fin 5) :
    (mxUnit i + mxUnit j).prod (fun k e => v k ^ e) = v i * v j := by
  rw [Finsupp.prod_add_index (by simp) (by intros; apply pow_add)]
  rw [mxOneEval, mxOneEval]

theorem mxScore (x : Cube 5) :
    polynomialValue mxP x =
      2 * cubeCoord x 0 * cubeCoord x 1 + cubeCoord x 3 + cubeCoord x 4 +
      cubeCoord x 2 * cubeCoord x 3 - cubeCoord x 2 * cubeCoord x 4 := by
  let v := cubeCoord x
  have he (t : Fin 5) : (mxExp t).prod (fun k e => v k ^ e) =
      (![v 0 * v 1, v 3, v 4, v 2 * v 3, v 2 * v 4] : Fin 5 → ℝ) t := by
    fin_cases t <;> first | exact mxOneEval v _ | exact mxPairEval v _ _
  change (MvPolynomial.eval v) mxP = _
  simp only [mxP, map_sum, MvPolynomial.eval_monomial, he]
  simp [Fin.sum_univ_succ, mxCoef, v] <;> ring

set_option maxHeartbeats 2000000 in
theorem mxExactSupport (a b : Bool) (y : Cube 3) :
    polynomialValue mxP (mxPoint a b y) ≠ 0 ↔ mxHit a b y = true := by
  rw [mxScore]
  cases a <;> cases b <;> cases h : y 0 <;> cases j : y 1 <;> cases k : y 2 <;>
    norm_num [cubeCoord, mxPoint, mxHit, mxSelector, h, j, k]

set_option maxHeartbeats 2000000 in
theorem mxEveryFiber :
    ∀ y : Cube 3, ((Finset.univ : Finset (Bool × Bool)).filter
      (fun x => mxHit x.1 x.2 y = true)).card = 2 := by decide

set_option maxHeartbeats 2000000 in
theorem mxOneGraphCapacity :
    ∀ a b : mxLit, ((Finset.univ : Finset (Cube 3)).filter
      (fun y => mxHit (mxRead a y) (mxRead b y) y = true)).card ≤ 6 := by decide

def mxMiss (a b c d : mxLit) (y : Cube 3) : ℕ :=
  ((Finset.univ : Finset (Bool × Bool)).filter (fun x =>
    mxHit x.1 x.2 y = true ∧
    x ≠ (mxRead a y, mxRead b y) ∧ x ≠ (mxRead c y, mxRead d y))).card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem mxMissBudget (a b c d : mxLit) :
    4 ≤ ∑ y : Cube 3, mxMiss a b c d y := by
  let h (l r : mxLit) (y : Cube 3) : ℕ :=
    if mxHit (mxRead l y) (mxRead r y) y = true then 1 else 0
  have hc : ∀ l r : mxLit, (∑ y : Cube 3, h l r y) ≤ 6 := by
    dsimp only [h]
    decide
  have localBound (u v w z s : Bool) :
      2 ≤ ((Finset.univ : Finset (Bool × Bool)).filter (fun x =>
        ((x.1 == x.2) == s) = true ∧ x ≠ (u,v) ∧ x ≠ (w,z))).card +
        (if ((u == v) == s) = true then 1 else 0) +
        (if ((w == z) == s) = true then 1 else 0) := by
    revert u v w z s
    decide
  have hb (y : Cube 3) : 2 ≤ mxMiss a b c d y + h a b y + h c d y :=
    localBound _ _ _ _ _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hb y)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Finset.prod_const, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul] at hs
  have h₁ := hc a b
  have h₂ := hc c d
  omega

theorem mxMissAttained :
    (∑ y : Cube 3, mxMiss (0,false) (2,true) (0,true) (2,false) y) = 4 := by
  decide
```
