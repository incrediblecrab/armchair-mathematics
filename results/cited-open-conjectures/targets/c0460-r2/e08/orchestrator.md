{
  "action": "deepen",
  "reason": "A bridge reduction can exclude an entire class at every rank: in a counterexample with the fewest edges, all cycles must lie in one bridgeless component. This is stronger than advancing the rank cutoff by one.",
  "hypothesis": {
    "idea": "Delete a bridge ab and call its sides A and B. Orient it so x=ecc_A(a)≤ecc_B(b)=y. Replace A by a path of length x starting at a, retaining ab. This preserves the radius and does not increase R.",
    "why": "Eccentricities in B are unchanged. The minimum eccentricity on the A side is y+1, attained at a both before and after replacement. For x≥1, let K be A with a new leaf at a. Its diameter is at least x+1, so the cited Yang–Lu bound gives R(K)≥(x+1)/2+√2−1=R(P_{x+2}). The original contribution of A and ab is R(K)−(1−1/√d_G(b))/√(d_A(a)+1). For the replacement path the same formula uses P_{x+2} and denominator √2. Since d_A(a)≥1, the path subtracts at least as much. The case x=0 changes nothing.",
    "compute": "Verify the graft identity and apply it to any bridge separating two cyclic sides: the shallower side is cyclic, so replacement strictly reduces the edge count. Combined with the degree-two deletion result, this leaves a single bridgeless core with all core edges direct and only short pendant tails. Rerun the rank-free radius and edge-weight bounds with a_i=c_i on every core vertex; no bridge-length enumeration is needed."
  }
}
