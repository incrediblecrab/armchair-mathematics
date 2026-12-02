{
  "action": "deepen",
  "reason": "Order 20 is the first unresolved order. An exhaustive search there tests every tree shape, whereas extending either failed family would cover only a restricted class.",
  "hypothesis": {
    "idea": "Two nonisomorphic trees among the 823,065 unlabeled trees of order 20 have identical stable principal specializations.",
    "why": "The pole order at q=1 forces a collision to occur within one order. The existing modular sieve can rule out order 20 exactly if it separates every pair.",
    "compute": "Enumerate all order-20 trees, retain their canonical encodings, and verify that there are 823,065 distinct encodings. Evaluate the rooted recurrence at q=3 modulo 998244353, then at q=9 within tied buckets, checking denominator invertibility. For every surviving pair, compare the exact integer coefficients of D_20(q) ps(X_T) through degree 190, its degree bound. Report a counterexample only with both tree encodings, a nonisomorphism certificate, and the common exact numerator. Otherwise report the number of trees separated."
  }
}
