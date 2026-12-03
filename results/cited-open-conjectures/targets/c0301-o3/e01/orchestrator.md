{
  "action": "team",
  "reason": "Test three regimes in parallel: small parameters exhaustively, rank two to high degree, and larger ranks where the product predicts identical series for distinct boundary labels.",
  "hypothesis": {
    "idea": "A first discrepancy may depend on degree, on interactions among interior boundary labels, or on two inequivalent boundaries that the theta product cannot distinguish.",
    "why": "Rank two permits an independent local count. In larger ranks, an exact product collision gives a targeted test: if the two admissible counts differ at any degree, at least one boundary is a counterexample.",
    "compute": "1. For n=3,4 and k=1,2,3, enumerate all boundary compositions and admissible partitions through weight 12. Test admissibility by a rowwise maximum-path recurrence with the prescribed -1 and 0 vertices. Compare exact coefficients with the truncated product. 2. For n=2 and k=1,...,5, transfer between consecutive even-size columns through weight 80: at each positive odd size, its middle frequency plus the maximum of the two neighboring top frequencies plus the analogous bottom maximum must be at most k. 3. For n=4,...,8 and k=2,...,5, group boundaries by the exact vector of product exponents modulo 2n+2k; discard reversal pairs and compare low-weight admissible counts within each remaining group. For any mismatch, record the boundary, degree, and both integer coefficients for independent verification."
  }
}
