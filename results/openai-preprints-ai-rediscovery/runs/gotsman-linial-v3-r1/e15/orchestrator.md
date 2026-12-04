{
  "action": "deepen",
  "direction": "bound",
  "reason": "Target the gap between exactly two hits per pivot fiber and two hits on average. Rare exceptional fibers need not invalidate the low-degree identities used to decode the typical fibers.",
  "hypothesis": {
    "idea": "Choose a degree-d pivot monomial, let s(y) count hits in its fiber, and assume E[s]=2. Write δ=Pr[s=1]. Aim to prove W_k/ρ ≤ C(d/√k + δ) when δ<1/64. This would exclude near-two-fiber counterexamples whenever δ≤d/√k.",
    "why": "Weight each pivot atom by p(x,y) times the pivot parity, normalized so the weights sum to one. Its moments M_T have degree at most |T| in y. Write A_i=M_{i}. On every fiber with at most two hits, (1−A_i²)((A_j ± M_{ij})²−(1±A_i)²)=0 for i≠j: if A_i is not ±1, splitting on pivot bit i isolates both atoms. Since E[(s−2)₊]=δ, the exceptional probability is at most δ. A nonzero multilinear polynomial of degree at most six is nonzero on at least 1/64 of the cube, so these identities hold everywhere.",
    "compute": "Use the identities to build a decoder with at most two atoms per fiber, agreeing with the ternary sign wherever s≤2. The exceptional fibers carry at most 3δ expected hits, so replacing them costs O(δ) in normalized squared L² error. The substantive test is to bound the decoder’s Walsh tail uniformly when the separating pivot i depends on y; a union bound over all candidate pivots would lose the desired degree dependence."
  }
}
