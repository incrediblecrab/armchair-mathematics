```lean
abbrev mxLit := Fin 4 × Bool

def mxRead (l : mxLit) (y : Cube 3) : Bool :=
  xor l.2 ((![false, y 0, y 1, y 2] : Fin 4 → Bool) l.1)

def mxSelector (y : Cube 3) : Bool := if y 0 then y 1 else y 2

def mxHit (a b : Bool) (y : Cube 3) : Bool :=
  (a == b) == mxSelector y

set_option maxHeartbeats 2000000 in
theorem mxEveryFiber :
    ∀ y : Cube 3, ((Finset.univ : Finset (Bool × Bool)).filter
      (fun x => mxHit x.1 x.2 y = true)).card = 2 := by decide

set_option maxHeartbeats 2000000 in
theorem mxOneGraphCapacity :
    ∀ a b : mxLit, ((Finset.univ : Finset (Cube 3)).filter
      (fun y => mxHit (mxRead a y) (mxRead b y) y = true)).card ≤ 6 := by decide

#check MvPolynomial.support_add
#check MvPolynomial.support_monomial_subset
#check MvPolynomial.coeff_monomial
#check MvPolynomial.totalDegree_add
#check MvPolynomial.totalDegree_monomial
#check MvPolynomial.eval_monomial
#check MvPolynomial.totalDegree_le_iff
#check MvPolynomial.totalDegree_mul
#check MvPolynomial.induction_on'
#check Finsupp.prod_add_index
#check Fintype.card_pi
#check Finset.card_le_card_of_injOn
#check Finset.card_le_card_of_surjOn
```
