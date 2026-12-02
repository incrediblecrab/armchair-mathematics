{
  "action": "extremes",
  "reason": "Search for the smallest failing order. The 7,914 comparisons cover selected families, but none rules out every rival at a given order.",
  "hypothesis": {
    "idea": "A rival with several unsaturated internal vertices could have a smaller spectral radius than the complete tree even if its mean distance is larger.",
    "why": "Mean distance is a lower bound on the spectral radius, not an ordering criterion. Searching all degree sequences at fixed maximum degree tests this possibility without assuming where the unsaturated vertices lie.",
    "compute": "Enumerate all unlabelled trees in increasing order through n=18. Group by actual maximum degree Δ, construct the consecutively filled tree C for each group, and skip only its isomorphism class. Discard T immediately if its exact mean transmission exceeds U(C). Otherwise refine integer power bounds for both trees; use exact characteristic polynomials and root isolation if bounds do not separate. A counterexample requires U(T)<L(C) or an equivalent exact root comparison; return its edge list and certificate. If none fails, report the fully exhausted orders and extend the Δ=3,4 search first."
  }
}
