{
  "action": "deepen",
  "reason": "The evidence favors positivity. Size 14 is the next exhaustive test: the all-k certificate worked through size 13 without subdivision, and it tests interior degrees as well as edges.",
  "hypothesis": {
    "idea": "Every size-14 coordinate not already settled by the row formula or equal-prefix factorization is nonnegative for every integer k≥1.",
    "why": "The remaining strict dominance pairs include shapes missed by the hook and width-three searches. Testing all of them requires no assumption about where a negative coefficient might occur.",
    "compute": "Compute F(q,t) for each remaining pair by branching, reusing one degree-14 Hall–Littlewood transition matrix. Apply the small-k, lattice-chamber, and exterior-offset checks from size 13. A negative forward difference is not a witness: subdivide that chamber or locate an actual A(k,d)<0. Verify any such coefficient independently by a finite-variable Macdonald difference operator and Hall–Littlewood inversion, and report λ, μ, k, d and the exact integer."
  }
}
