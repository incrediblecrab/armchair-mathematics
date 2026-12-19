{
  "action": "deepen",
  "reason": "The moment tests leave 274 nonzero triples unresolved: positive moments can coexist with a negative coefficient. At each evaluation point, one orthogonality solve gives every Schur coefficient for a fixed μ and k, so six batches cover all 274 triples.",
  "hypothesis": {
    "idea": "For μ=(5,4,2,1) or (5,4,3,1) and k=3,4,5, a nonzero Schur coefficient may have a negative individual q-coefficient despite passing every moment test.",
    "why": "These shapes already exhibit exact vanishing for some λ. Testing every degree of the remaining coefficients distinguishes genuine positivity from cancellation that the first four moments cannot detect.",
    "compute": "For each (μ,k), evaluate at L+1 distinct nonsingular points modulo 2^127−1, with L=Σ_c(arm(c)+k(leg(c)+1)). Use (2.1) to solve for the monic P_μ in the dominated Schur basis, then multiply by the cell product (1.1). Interpolate each numerator B_λ and lift its coefficients using the established bound n!(2n)^n<p/2. Divide by (1−q)^n over the integers, check the remainder, and inspect every quotient coefficient. For a negative entry, report (μ,λ,k,d), its exact value, and the numerator coefficients through degree d so the binomial-sum certificate can be checked directly. If none is negative, record the six batches as settled, not the general conjecture."
  }
}
