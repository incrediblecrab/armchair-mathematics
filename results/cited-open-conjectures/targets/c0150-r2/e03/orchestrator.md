{
  "action": "deepen",
  "reason": "Order 21 is the first possible counterexample size. A two-stage sieve can test all 2,144,505 unlabeled trees at that order, with exact polynomial comparison needed only for surviving pairs.",
  "hypothesis": {
    "idea": "Two nonisomorphic 21-vertex trees have the same stable principal specialization.",
    "why": "The exhaustive exclusions stop at order 20. Testing every shape at order 21 avoids assumptions about which families might collide.",
    "compute": "Enumerate all 2,144,505 distinct canonical tree encodings. Check that D_21 is nonzero modulo 998244353 at q=3 and q=9. Bucket trees by S_T(3), then split tied buckets by S_T(9) using the rooted recurrence. If every bucket splits into singletons, order 21 is excluded. For each surviving pair, compare the exact integer coefficients of D_21 S_T through degree 210, the full degree bound. Report a counterexample only with both edge lists, distinct canonical encodings, and the common exact numerator."
  }
}
