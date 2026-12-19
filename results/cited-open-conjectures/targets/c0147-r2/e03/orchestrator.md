{
  "action": "deepen",
  "reason": "The moment tests leave the signs of individual coefficients unresolved. Reciprocity makes a complete exact test of both shapes feasible: at k=3,4,5, no degree above 83 needs to be computed.",
  "hypothesis": {
    "idea": "Test every Schur target for μ=(3,3,2,2,1,1) and (4,3,3,2,1) at k=3,4,5 for a negative coefficient missed by the moment tests.",
    "why": "Under q↦1/q, (2.1) scales the entire degree-n Gram matrix by q^((k−1)n), so monic orthogonality leaves P_μ unchanged. The normalized cell product G=∏[arm+k(leg+1)]_q is reciprocal of degree D. Thus each normalized Schur coefficient is reciprocal about D/2, respectively 17k−2 and 16k. It is a polynomial: integrality of J leaves only a possible pole at q=1, and G·P_μ is regular there because the limiting Gram matrix is positive definite.",
    "compute": "On the Schur basis indexed by λ≤μ, form the Gram matrix from (2.1). Fix [s_μ]P_μ=1 and solve the orthogonality equations against every s_λ with λ<μ by exact series recurrence at q=0, where the Gram matrix is the identity. Multiply by G and inspect every coefficient through D/2 inclusive. If one is negative, report (μ,λ,k,d) and its exact value, then verify it independently with the filling expansion; otherwise record the six complete positivity checks."
  }
}
