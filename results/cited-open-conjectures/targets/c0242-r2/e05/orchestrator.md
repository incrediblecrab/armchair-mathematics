{
  "action": "deepen",
  "reason": "Two adjacent windows from a single odd binomial row determine the whole prefix up to one bit. This lets us test unrestricted profiles at several sizes with one kernel enumeration, without assuming reflection symmetry.",
  "hypothesis": {
    "idea": "Look for two nontrivial or trivial signed binomial relations that fit together as consecutive windows and give a polynomial that stays Boolean long enough to reach deficit four.",
    "why": "For odd N, a window has zero Nth difference exactly when u_k=F(k)-F(N-k) satisfies Σ_{k<N/2} (−1)^k C(N,k)u_k=0. For windows starting at 0 and 1, the two sets of reflection pairs form the single path 0,N,2,N−2,…,1,N+1. Thus an ordered pair of ternary kernel vectors and F(0) determine every bit through N+1. Any counterexample at n=N+1, N+2, or N+3 must occur this way, since its degree is less than N.",
    "compute": "Enumerate the ternary half-row kernels exactly for odd N in increasing order, skipping rows where the prime bound settles all three target sizes. Include the zero vector and both signs of every relation. Glue every ordered pair along the path for both initial bits, rejecting values outside {0,1}. Compute each surviving nonconstant prefix's exact forward differences; its interpolant gives the only possible continuation of degree below N. Evaluate through N+3 while Boolean. Report an explicit profile and its highest nonzero difference if the deficit reaches four; claim exhaustive exclusions only for fully enumerated rows."
  }
}
