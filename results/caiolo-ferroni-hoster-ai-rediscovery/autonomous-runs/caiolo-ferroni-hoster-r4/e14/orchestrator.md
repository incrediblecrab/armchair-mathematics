{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but one tractable nonpaving family remains worth testing: gain arrangements in which the same parameter controls dependencies around every cycle. Their contractions stay in the family, so the search need not enumerate individual flats.",
  "hypothesis": {
    "idea": "Take a complete multipartite graph G with a marked vertex set U. Over C use columns e_i for i in U and e_i−a e_j for each edge ij and every qth root of unity a, with integer q≥2. Vary part sizes, marks per part, and q independently.",
    "why": "Two distinct gains on one edge span both endpoint axes, whereas gain choices consistent around a cycle span only a hyperplane on its vertices. Removing selected axis columns changes which coordinate subspaces are flats without removing those cycle dependencies.",
    "compute": "Start in ranks 9–12 at q=2,3,4,8. Group flats by a zero set Z and a partition of its complement into connected blocks B. Z is admissible iff every isolated vertex of G[Z] is marked. Each partition has multiplicity q^(Σ_B(|B|−1)). Contract by deleting Z and shrinking the blocks; mark a block iff it meets U, has size at least two, or neighbors Z. The quotient is again complete multipartite. Use the exact upper-interval recurrence H(s,t)=(−x)^r−Σ_{s<w≤t}(−1)^j(1+x+⋯+x^j)H(w,t), where r=ρ(s,t), j=ρ(s,w), and H(t,t)=1. Apply square-free Sturm counting; certify any deficit by rebuilding that explicit matroid's polynomial via the defining Möbius-kernel inversion."
  }
}
