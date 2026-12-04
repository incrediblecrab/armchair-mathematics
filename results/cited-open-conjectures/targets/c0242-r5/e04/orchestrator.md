{
  "action": "deepen",
  "reason": "At 8199, three primes give compatible exact constraints before branching. Proving reflection rigidity here would exclude both 8199 and 8200; finding a nonzero asymmetry would give a concrete candidate to test, not yet a counterexample.",
  "hypothesis": {
    "idea": "For n=8199, the zeroth and second centered moment equations force every reflected difference a_k=F(k)−F(n−k) to vanish.",
    "why": "The 911 seed gives a₀=0. Since 8199=2·4099+1, Lucas reduction gives a₀−a₁−2a₄₀₉₉≡0 mod 4099, forcing a₁=a₄₀₉₉=0. Since 8199=8191+8, the two moment equations reduce to signed binomial rows on k=0,…,8 with weights 1 and (8−2k)². Their absolute-sum bounds are 256 and 2048, both below 8191, so both equations hold over the integers. Together they force a₄=a₇=a₈=0, a₆=−a₂ and a₅=−a₃.",
    "compute": "Branch on the first nonzero a_t, normalized to +1. For each prime p with n/2<p≤n−t, Lucas reduces both equations to the strip t≤k≤n−p. Process the shortest strips first and join surviving assignments on their shared indices. Record a reproducible exclusion for each t. If a nonzero vector survives both exact equations, solve the two odd centered moments over its compatible Boolean pair assignments and require an explicit nonconstant support with all four integer moments zero."
  }
}
