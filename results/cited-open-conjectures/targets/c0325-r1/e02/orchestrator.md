{
  "action": "deepen",
  "reason": "The gluing search found balanced bases but did not check whether their region posets are lattices. That check can either rule out the entire two-copy family or isolate specific gluings for an all-base test.",
  "hypothesis": {
    "idea": "Every one of the 4,368 nice hexagon seed–singleton choices has a balanced base whose seed poset is a lattice.",
    "why": "At a balanced base, the masks omitting the shared plane form a principal ideal and those containing it form a principal filter. If the seed poset is a lattice, pairs agreeing on the shared bit therefore form a sublattice. The diagonal glued base then has both the required polynomial and the lattice property.",
    "compute": "For each seed–singleton choice, enumerate bases with U=Q and test joins by exact mask inclusion until one passes. For any choice with no passing base, test every compatible base pair (b,c) of its two-copy gluing, including asymmetric pairs. Compare U_b U_c + V_b V_c/t with (1+t)Q². For every polynomial match, find two masks with distinct minimal common upper bounds or record the base as a lattice. Claim a counterexample only with explicit normals, a verified nice partition, and exclusions covering every glued base."
  }
}
