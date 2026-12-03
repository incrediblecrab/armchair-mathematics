{
  "action": "deepen",
  "reason": "Two actions attaining 2/7 come from degree-three projective groups. A single torus calculation can screen every maximal stabilizer in both PSL₃(q) and PSU₃(q), isolating the cases where the margin could be smaller.",
  "hypothesis": {
    "idea": "Every maximal coset action of a simple PSL₃(q) or PSU₃(q) has δ ≥ 89/325. The only stabilizers needing a second count are those whose exponent is divisible by the full projective Singer torus order.",
    "why": "Set ε=1 for PSL and −1 for PSU, and N=(q²+εq+1)/gcd(3,q−ε). The cyclic Singer torus has normalizer of order 3N, and its distinct conjugates intersect trivially. For a stabilizer H, put D=gcd(N,exp(H)). Exactly N−D elements per torus have order not dividing exp(H), so δ ≥ (N−D)/(3N). Every prime divisor of N is at least 7: thus D<N already gives δ ≥ 2/7.",
    "compute": "Apply the divisibility test to the classified maximal subgroups, retaining every D=N case. For Singer normalizers, count the disjoint regular elements of the (2,1)-torus whose orders do not divide the stabilizer exponent. For surviving subfield or exceptional embeddings, determine which ambient classes meet H and sum 1/|C_G(g)| over the missing classes. Report a counterexample only if that exact sum is below 89/325."
  }
}
