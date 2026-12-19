{
  "action": "deepen",
  "reason": "At n=8194 the prime bound gives degree at least 8190, so a counterexample must have degree exactly 8190. This size also gives a particularly cheap start to an unrestricted search: the first sieve prime forces four bit equalities outright.",
  "hypothesis": {
    "idea": "Search all profiles at n=8194 by growing the two endpoint blocks inward, without assuming reflection symmetry, sparse support, or constant tails.",
    "why": "Here N=n−3=8191 is prime, so S_h≡F(h)−F(h+8191) modulo 8191 forces equality for h=0,1,2,3. For each subsequent prime p>N/2, writing r=N−p gives S_h≡Σ_{j=0}^r (−1)^j binom(r,j)[F(h+j)−F(h+p+j)] modulo p. This constrains only the exposed blocks [0,n−p] and [p,n]; no assumption about the unseen middle is needed.",
    "compute": "Fix F(0)=0 by complementation and process primes downward from 8191. At each step enumerate the newly exposed left and right strips separately, hash their four residue contributions, and join on the target vector from the already assigned bits. Retain every matching assignment, not just one per residue. Reaching p=4099 leaves only weights 4096,4097,4098 free; enumerate those eight completions per survivor and compute all four S_h over the integers. Report a nonconstant survivor with its support and exact window vector, or an exhaustive exclusion. If a prime gap makes the join infeasible, report the last fully processed prime and survivor count rather than claiming exclusion."
  }
}
