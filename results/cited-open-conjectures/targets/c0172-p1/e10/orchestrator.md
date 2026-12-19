{
  "action": "deepen",
  "reason": "The single-target closure points to coupled high stars. Three targets matter even if every pair passes: in a proper four-coloring of K₂,₂,₂, at most one part can use two colors. Any two of the three unions of two parts can see three colors simultaneously, but all three cannot. This is a search pattern, not a counterexample: properness must be forced by actual stars.",
  "hypothesis": {
    "idea": "A small plane core has two or three degree-four or degree-five targets that are jointly blocked by low stars, although every proper subset of the targets is satisfiable. Only a subset of the low stars may need to stay locked, leaving room to triangulate.",
    "why": "Searching for a blocked target set before filling faces separates two exact questions: which neighborhoods cause the conflict, and whether those neighborhoods can be preserved in a near-triangulation.",
    "compute": "Revisit the order-5–9 plane cores, then increase order. For selected low stars form the inequality graph by making each selected neighborhood a clique. For each target choose a neighbor triple and add its three inequality edges. The targets are jointly blocked exactly when every triple choice gives a non-4-colorable graph. Test pairs and triples, retaining inclusion-minimal blocked target sets. Enumerate alternative minimal sets of necessary low stars; for each, try every outer face and triangulate the others without adding neighbors to any locked vertex or target. For a successful filling, output its facial walks and independently count unrestricted valid maps on the final graph."
  }
}
