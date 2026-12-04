{
  "action": "deepen",
  "direction": "P",
  "reason": "The unequal-edge ellipse search left numerical gaps, not counterexamples. Diameter normalization gives a new exact reduction: increasing the physical Gram matrix makes every line-budget constraint harder, and at a maximal Gram matrix the diameter edges contain a spanning tree. This reduces the search to finitely many star and path cases.",
  "hypothesis": {
    "idea": "Every diameter-one tetrahedron admits a mass-6V/4 certificate for all directions parallel to a chosen pair of opposite edges and any two additional directions, even when neither chosen edge is a diameter.",
    "why": "In the logged coordinates, use an artificial transverse Gram matrix G with diagonal A²,B², where A+B=2. Center the ellipse at (t−A/2)d and take radius parameter R(t)=1/4+r(t−A/2). The clipping conditions |d₁|≤1/2+Br and |d₂|≤1/2−Ar give slice mass min(t/A,(1−t)/B), whose integral is exactly 1/4. This preserves the target mass while allowing unequal transverse speeds.",
    "compute": "First prove the spanning-tree reduction: if the tight edge vectors do not span, add a small rank-one form annihilating them. Then, on each tree stratum, seek A,B>0, G positive definite, d,r satisfying the clipping conditions, G dominating the physical transverse Gram matrix, and (P−d)ᵀG(P−d)−det(G)r²≥‖c+P₁u+P₂v‖² for each of the two slopes P. Eliminate r first by taking the feasible value nearest zero. Use exact inequalities to certify the remaining cases or isolate a rigorously infeasible slope pair; the latter refutes this certificate, not P."
  }
}
