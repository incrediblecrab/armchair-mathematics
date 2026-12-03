{
  "action": "deepen",
  "reason": "At k=2 the near-tight chain has 5t+2 vertices and independence number 2t+1. Lowering that number by just one at fixed order gives a strict counterexample with unit weights. Rewiring faces tests this directly without requiring another cap to fit an unchanged seam.",
  "hypothesis": {
    "idea": "Several coordinated path flips in the near-tight chain can destroy every independent set of size 2t+1 while preserving planarity and odd girth seven.",
    "why": "Every face of the chain is a heptagon: each expansion preserves the old face perimeter and creates two heptagons. When two faces share a path of length s with private interior and their union is a disk with simple boundary, removing that path exposes a cycle of length 2(7−s). Reinserting it between a different pair of opposite boundary vertices preserves the vertex count and both face lengths. It need not preserve global odd girth, which must be checked separately.",
    "compute": "Start at t=3 and increase t. For patches with disjoint face interiors, allow either the original path or any valid opposite-pair replacement. Search the choices jointly: whenever a candidate has an independent set S of size 2t+1, require a selected edge inside S; whenever it has a triangle or 5-cycle, forbid retaining all edges of that cycle. Repeat on new embeddings reached by valid flips even if a single flip does not improve α. For a hit, publish the edge list, planar embedding, exact odd girth and exact α. With α≤2t the certificate is 2|V|−5α≥4."
  }
}
