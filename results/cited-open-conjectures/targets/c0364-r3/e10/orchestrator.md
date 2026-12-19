{
  "action": "deepen",
  "reason": "Test exact denominator four at rank seven. Every such vertex projects to a nonzero parity mask, so the rank screen can be reused. The earlier four-hive certificates cannot: applied after halving, they give four hives at twice the boundary, not at the base boundary.",
  "hypothesis": {
    "idea": "Every rank-seven hive vertex of exact denominator four forces at least four integral hives with the same boundary.",
    "why": "Write the vertex as H/4 and its residue as r = a + 2b modulo four, with binary interior vectors a ≠ 0 and b and zero boundary residues. A rhombus row Rᵢ can be tight only if Rᵢa is even and Rᵢb ≡ −Rᵢa/2 modulo two. The surviving rows must have rank 15 over the rationals. This filters lifts before any boundary search.",
    "compute": "Enumerate lifts of the rank-surviving parity masks up to symmetry. Start with the least nonnegative slack residues ℓ = RH mod 4 and branch on the six-slack balances. Close a leaf if its potentially tight rows have rank below 15 or if four distinct integral zero-boundary corrections x satisfy 4Rx ≥ Rr − ℓ; then (H−r)/4+x are four base hives. Save checkable leaf witnesses. For an unresolved leaf, seek an integral lift H with integral partition boundary after division by four and a full-rank tight set. Enumerate its base hives exactly. If there are three and they are noncollinear, H itself is a sixteenth hive at stretch four, outside the fifteen sums of four base hives. If they are collinear, compute exact stretch counts to test both laws rather than treating fractionality alone as a counterexample."
  }
}
