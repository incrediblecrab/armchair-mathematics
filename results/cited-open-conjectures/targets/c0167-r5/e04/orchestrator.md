{
  "action": "deepen",
  "reason": "A counterexample must have λ₃<1, so a small induced subgraph can exclude an entire family at every multiplicity. This gives a new exact test for the locked three-port masks that the parity argument could not reach.",
  "hypothesis": {
    "idea": "Screen locked mask supports for an induced subgraph H with λ₃(H)≥1. Even three disjoint induced edges suffice, but the spectral test also detects denser obstructions.",
    "why": "Let k=χ(G), c=(k−1)/k, L=λ₁, t=λ₂, and P=Σ_{j≥3}max(λⱼ,0)². Failure requires m<L(t+1). The Ando–Lin chromatic bound gives 2cm≥L²+t²+P, so completing the square yields P+(t−cL)²<2cL−(1−c²)L². Since L≥k−1, the right side is decreasing in L and is at most its value c²<1 at L=k−1. Thus P<1. By interlacing, any induced H with λ₃(H)≥1 rules out failure, including the equality case.",
    "compute": "For each locked support and port-join pattern, form H with one vertex per occupied mask in each clique and one per port class. Count the positive and zero eigenvalues of A(H)−I by exact inertia; three or more certify exclusion for every multiplicity. On surviving supports, repeat with extra twins to obtain multiplicity-specific exclusions. Report the surviving patterns and test those first for m<L(t+1); for any survivor of that test, certify R<t+1 by an exact degree sum and eigenvalue isolation."
  }
}
