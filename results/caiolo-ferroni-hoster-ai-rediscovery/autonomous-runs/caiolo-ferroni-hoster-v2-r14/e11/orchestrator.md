{
  "action": "deepen",
  "reason": "The complete graph was extremal when each plane contained two legs. The next test is whether putting three or more legs in one plane is worse than putting each pair in a separate plane. The previous edge-sign bounds do not control that difference.",
  "hypothesis": {
    "idea": "Use disjoint legs A_i of sizes at least 3. Take cyclic flats ∅, the legs, unions of legs indexed by selected proper blocks B, and E, of ranks 0, 2, 3, 4. Require |B|≥2 and let distinct blocks share at most one index. Test the duals. This allows many rich planes through one leg without letting two planes contain the same pair.",
    "why": "The rank-4 line–plane correction formula makes the contribution Δ_B of a single block additive across compatible blocks: every new line–plane incidence belongs to exactly one selected plane. Thus the worst separator sign becomes a weighted packing problem, and an integral optimizer specifies the matroid itself.",
    "compute": "At each existing separator −t with desired sign ε, compute c_B=ε(Γ_{single B}−Γ_empty)(−t). Start with all favorable pair blocks, of total cost Σ_{i<j}min(0,c_ij). Selecting a larger B changes that cost by c_B−Σ_{i<j in B}min(0,c_ij). Minimize the sum of these changes subject to each pair being used at most once. Start with equal and two-size legs on Fano and affine-plane block systems, then optimize unrestricted block packings on small profiles. A failed separator is only a lead: reconstruct the selected blocks, verify the cyclic-flat axioms, and require direct kernel inversion and an exact Sturm root-count deficit before reporting a counterexample."
  }
}
