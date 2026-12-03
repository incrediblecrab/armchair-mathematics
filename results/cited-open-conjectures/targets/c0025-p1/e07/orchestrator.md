{
  "action": "deepen",
  "reason": "The evidence favors the bound, but does not prove it. The binary symplectic-plane certificates admit an all-rank estimate, and the same construction can test every field size without relying on class-table coverage.",
  "hypothesis": {
    "idea": "Every simple PSp(2m,q) acting on nondegenerate planes satisfies the bound. For q=2 and m≥5, the previously constructed classes alone should contribute at least 181/660, strictly above 89/325.",
    "why": "For a primary factor f^e of P, put Q=q^deg(f). The local norm-one centralizer has order Q^(e−1)(Q−χ), with χ=1 for split and −1 for nonsplit. Relative to uniform polynomial weight, split factors only help; each nonsplit factor costs at most 1/(Q+1), regardless of multiplicity.",
    "compute": "Verify the local centralizer formula. In the binary construction, retaining only the t and t+1 restrictions and the t+1 weight gives masses b_0=1, b_1=0, b_2=5/12 and b_j=1/3 thereafter. For I_d monic irreducibles of degree d, the remaining loss is at most Σ I_d b_(m−d)/(2^d(2^d+1)), over 2≤d≤m. Use I_2=1 and I_d≤2^d/d: the unweighted sum is ≤1/20+1/12=2/15. For m≥5 this leaves ≥1/3−(5/12)(2/15)−(7/12)/(5·33)=181/660. Check m=3,4 directly. For q≥3 take all monic P with no field root: an invariant nondegenerate plane of trace a would force P(a)=0. Apply the same loss bound with b_j the root-free probability, computed by inclusion-exclusion; separate q=3 and degrees 2,3 where the estimates are tightest."
  }
}
