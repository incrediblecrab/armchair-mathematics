{
  "action": "deepen",
  "reason": "The mixed-cap exclusion relies on disjoint charging. Test a family where every two line constraints share a positive-rank cyclic flat, and where the rank of that intersection is strictly below the modular value.",
  "hypothesis": {
    "idea": "Index seven disjoint blocks P_i by the nonzero vectors of F₂³. Prescribe cyclic flats ∅, the blocks P_i, the seven line unions P_i∪P_j∪P_{i+j}, and E. Give them ranks 0, 5, d_L∈{9,10}, and 12, respectively, with |P_i|≥6. These data satisfy the cyclic-flat axioms: two point ranks sum to at least their line rank, and two line ranks sum to at least 18, strictly above 12+5.",
    "why": "Even after contracting a shared block, the two incident line constraints remain nonmodular. Varying block sizes changes the flag counts inside several lines at once. In particular, enlarging three collinear blocks versus three noncollinear blocks tests the effect of incidence while holding the block-size multiset fixed.",
    "compute": "Enumerate line-rank assignments up to Fano symmetry. Start with three blocks of size 6+t and the rest of size 6; then allow a second size scale on one block. Compute flags by cyclic core: in each cyclic-flat minor [Z,Y], count independent flats by block occupancies I satisfying |I∩(W∖Z)|<rk(W)−rk(Z) for every cyclic Z<W≤Y, with binomial multiplicities. A flat with core Z and k extra points has lower interval L(M|Z)×Boolean(k). This gives gamma coefficients polynomial in t. Screen finite parameters and large-t limits; certify a failure only at an explicit integer t by the defining incidence inverse and an exact square-free Sturm count."
  }
}
