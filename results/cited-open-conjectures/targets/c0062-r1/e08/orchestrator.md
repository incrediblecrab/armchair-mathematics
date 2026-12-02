{
  "action": "deepen",
  "reason": "Size 11 is the first possible failure. The chamber test can check every integer parameter and degree there, then at size 12; sampling more values of k would leave gaps at both sizes.",
  "hypothesis": {
    "idea": "Every strictly dominated pair at sizes 11 and 12 has nonnegative normalized coefficients for all k, as at sizes up to 10.",
    "why": "The census at k=2,3,4 supports this, but does not test the higher-k overlaps between q-layers. Those overlaps are where a negative contribution could survive normalization.",
    "compute": "Finish size 11 before size 12. For each pair compute B(q,t)=[P_mu(t)]J_lambda(q,t) by Pieri recursion and set L=deg_t B. For 1<=k<=L, divide B(t^k,t) exactly by (1-t)^n and inspect every coefficient. For k>L, use d=hk+r and the established Newton chamber test. If a Newton difference is negative, search that chamber for an actual integer point with negative value; the difference alone is not a witness. Verify any resulting (lambda,mu,k,d) independently by (4.2), and raise the lower bound on counterexample size only after every chamber at that size is certified."
  }
}
