{
  "action": "deepen",
  "reason": "A single small disk can represent many untested disks above order 15 by inserting degree-three vertices in different faces. Unlike a prescribed rainbow interface, a rainbow condition at a guarded face follows exactly from the new vertex’s open neighborhood.",
  "hypothesis": {
    "idea": "Search for a base disk H and a subset S of its bounded faces such that inserting one vertex adjacent to all three corners of each face in S produces a counterexample.",
    "why": "A coloring of H extends if and only if every selected face is rainbow and every vertex incident to no selected face already sees its required number of colors. Necessity follows by inspecting each new vertex and each untouched vertex. For sufficiency, give each new vertex the fourth color missing from its face: each touched corner then sees three distinct colors on the other two corners and the new vertex.",
    "compute": "Enumerate base disks by increasing order, initially through 12 vertices, skipping masks with |V(H)|+|S|≤15. Keep the face mask symbolic: for each candidate mask, solve the exact extension criterion on H. A successful base coloring rules out every mask that selects only its rainbow faces and touches every vertex deficient under that coloring; exclude all such masks at once. If a mask fails, output the expanded adjacency list and independently certify its exact minimum deficit d>0 with an assignment attaining d and a checkable UNSAT proof for deficit ≤d−1 on the unrestricted expanded graph."
  }
}
