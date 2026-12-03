{
  "action": "team",
  "reason": "At k=1 the claim follows from Kostka–Foulkes positivity and the normalized hook factors. Start at k=2 and test three regimes in parallel rather than assuming a small-degree search will expose a failure.",
  "hypothesis": {
    "idea": "Test for a negative coefficient in three regimes: unrestricted small partitions, large partitions of bounded length, and large k where distinct powers of q separate after q=t^k.",
    "why": "The first test covers all shapes without bias. The second can reach much larger sizes: specialization to three variables preserves every P_mu coefficient with length(mu) at most three. The third tests whether positive contributions at small k mask a negative term.",
    "compute": "1. For n<=12 and k=2,3,4,5, construct both monic bases by triangular orthogonalization in the Schur basis. Use power-sum norms z_rho times the product of (1-t^(k*r))/(1-t^r) over parts r for Macdonald, and z_rho times the product of 1/(1-t^r) for Hall–Littlewood. Multiply the Macdonald vector by the product of [k*a(s)+l(s)+1]_t over cells, then extract its Hall–Littlewood coordinates. 2. Independently use the three-variable Macdonald difference operator to test larger two- and three-row shapes, prioritizing targets strictly below lambda in dominance. 3. For small shapes compute the transition coordinate with q symbolic, then specialize at k=n+1, 2n+1, and 4n+1 before inspecting signs. For any hit, record (lambda,mu,k,d) and independently recompute the exact coefficient of t^d in that normalized P_mu coordinate."
  }
}
