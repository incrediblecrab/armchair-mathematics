{
  "action": "deepen",
  "reason": "The surviving mask has three pairs with the same sum: 0+53=1+52=15+38. This gives an exact six-hit test on elliptic curves without needing complete slope lists for the unresolved quintets.",
  "hypothesis": {
    "idea": "One of the two elliptic curves from these six indices may have rank zero, reducing the possible slopes for the entire mask to a finite list.",
    "why": "Put x=a/q and X=x(x+53). The three paired products are X, X+52, and X+570. If all six terms are squares, their product gives Y²=X(X+52)(X+570), with Y the product of the six integer roots divided by q³. Since 4X+2809=(2x+53)², the same hits also give Z²=(4X+2809)X(X+52)(X+570).",
    "compute": "Compute certified rank bounds for both curves. If either has rank zero, enumerate its rational points, recover every x>0 with X=x(x+53), and test each reduced numerator-denominator pair (a,q) against all 13 indices by integer square roots. If the test excludes this mask, apply it to other sextets formed by three equal-sum pairs in 0,…,56 and rerun mask coverage. A bounded point search alone is not an exclusion."
  }
}
