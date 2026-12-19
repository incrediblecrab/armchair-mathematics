{
  "action": "deepen",
  "reason": "The evidence favors positivity. A tractable stress test beyond the width-four results is to move two boxes across five or six conjugate rows. This eliminates the linear q term while keeping the entire dominance interval small enough for exact computation.",
  "hypothesis": {
    "idea": "Set λ′=a with a_r=2 and μ′=(a_1+2,a_2,…,a_{r−1},0). Test r=5 with all adjacent gaps a_i−a_{i+1} in {0,1,2}, then r=6 with gaps in {0,2}, at k=5,7,11.",
    "why": "The shapes have no common one-box deletion. Yet every proper prefix sum differs by exactly two between the conjugate endpoints, so there are at most 3^(r−1) intermediate partitions, regardless of size.",
    "compute": "Expand W_{μ′}(t) and the intermediate P_f(t,t^k) into monomials by horizontal-strip branching, retaining only exponents in the dominance interval. At each branching step at most two boxes can be missing from the retained prefix. Solve the unitriangular system for [P_{λ′}(t,t^k)]W_{μ′}(t), multiply by the full H_λ, and inspect its exact coefficients. Verify any negative entry independently by vertical Pieri subtraction, reporting λ, μ, k, degree, and coefficient."
  }
}
