{
  "action": "deepen",
  "reason": "The sparse searches leave dense profiles largely untouched. For odd n, primes just below n give exact necessary conditions on successively longer prefixes, so both reflection classes can be searched without a support or jump cutoff.",
  "hypothesis": {
    "idea": "Test every symmetric and complement-symmetric profile at n=8195, the first odd size above 8192 not excluded by the prime degree bound. Then advance through the admissible odd sizes up to 8255.",
    "why": "Write s_k=2F(k)−1 and impose s_{n−k}=εs_k. Pairing reflected sites leaves only centered moments j=1,3 for ε=1 or j=0,2 for ε=−1. For a prime n/2<p≤n, put r=n−p. Lucas's theorem reduces each surviving equation modulo p to Σ_{k=0}^r (−1)^k C(r,k)(r−2k)^j s_k=0. Thus each prime tests only the prefix through r. At n=8195 the first prime, 8191, needs just five signs.",
    "compute": "Fix s_0=1 by complementation and process primes in descending order. For each new prefix length, retain every extension satisfying both residues: split the new signs in half, tabulate their residue pairs, and match against the negative contribution of each retained prefix. After the last prime, enumerate any remaining signs through (n−1)/2. Discard constants and test all four full moments over the integers. For a hit, output the profile and its exact interpolating degree; count a row as excluded in these two classes only after exhausting every survivor."
  }
}
