{
  "action": "deepen",
  "reason": "Test (q,r,k)=(5,4,4). Every 36-term counterexample must contain a 25-term zero sum. This gives a necessary starting object in a new characteristic.",
  "hypothesis": {
    "idea": "Search for a 25-term zero-sum block B on {0,1}⁴, with at most four copies per site, that admits an unrestricted 11-term extension T. Such a B avoids length 5: in each coordinate, five bits summing to zero modulo 5 must all agree. By complementation B also avoids length 20.",
    "why": "Write N_j for the indexed zero-sum count of a 36-term sequence. Over F₅, F(y)=[X⁰]∏(1−yX^g) is divisible by (1−y)²⁰: expand each factor as (1−y)+y(1−X^g) and use I¹⁷=0 for the augmentation ideal of F₅[C₅⁴]. Thus (1−y⁵)F=0 modulo y²⁵−1. Comparing the constant coefficients gives 1−N₂₅≡N₂₀ mod 5. So N₂₀=0 forces N₂₅≥1; only the cube restriction is heuristic.",
    "compute": "Enumerate cube multiplicities modulo coordinate permutations and reflections, retaining length 25 and sum zero. Let Σ_j denote the set of indexed j-term sums. Grow T in multiplicity order, rejecting it as soon as Σ_j(T) intersects Σ_{5+j}(B) for any j≤|T|. This is exact: removing those 5+j terms from B and adding the j terms of T gives a 20-term zero sum, and every witness arises this way. For any length-11 survivor, output all multiplicities and verify [z²⁰X⁰]∏(1+zX^g)^{m_g}=0 over the integers."
  }
}
