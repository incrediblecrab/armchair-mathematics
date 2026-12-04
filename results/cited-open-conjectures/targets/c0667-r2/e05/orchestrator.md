{
  "action": "deepen",
  "reason": "Order 22 is the first unresolved order. Two rounds of family searches left it open, but a centroid enumeration can settle it from the definitions without relying on unverified lemmas.",
  "hypothesis": {
    "idea": "Every noncomet on 22 vertices has gap greater than that of C(5,12).",
    "why": "The enumeration has two disjoint cases: a unique centroid with rooted branches of sizes at most 10 totaling 21, or a centroid edge joining an unordered pair of rooted 11-vertex halves. The expected counts are 3,926,353 and 1,697,403 respectively, giving a completeness check.",
    "compute": "Certify a dyadic upper bound U for g(C(5,12)). For each noncomet, use a numerical estimate only to propose a rational t, then use exact Schur inertia to certify that exactly one eigenvalue exceeds t and exactly one exceeds t+U. This proves λ₂≤t<t+U<λ₁. Cache rooted-branch pivots and inertia counts at repeated thresholds. If the screen fails, isolate the top two eigenvalues exactly rather than discarding the tree. For any apparent counterexample, report its edge list and a certified gap upper bound strictly below the gap lower bounds for all eleven legal comet parameters k=0,…,10."
  }
}
