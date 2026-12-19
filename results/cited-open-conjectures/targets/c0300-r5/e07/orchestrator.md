{
  "action": "deepen",
  "reason": "The cyclic tests gave each patch only two neighbors. A planar K₄ with two opposite edges doubled gives each four-port patch three neighbors, so it tests whether several individually feasible boundary laws can hold simultaneously.",
  "hypothesis": {
    "idea": "Replace each vertex of this doubled-edge K₄ by a four-port patch, matching its ports to incident edges in facial order. Start with patches obtained by deleting adjacent vertices from the cube and the tight rings at L=8,12,16; allow different patches and orientations at the four vertices.",
    "why": "This changes the pattern of constraints rather than just lengthening a tested cycle. Four patches are still small enough to test the full fractional-coloring condition without assuming an eight-row witness.",
    "compute": "Enumerate symmetry-distinct layouts. Solve an LP for a distribution on compatible quadruples of port masks and local distributions on each patch’s independent sets. Require the mask marginals to agree and every vertex to have inclusion probability at least 3/8. This is exact: sample the mask quadruple first, then sample each patch conditional on its mask. For any infeasible layout, output the edge list and integer dual weights, verify planarity, triangle-freeness and maximum degree three, and independently certify 8α_w<3w(V) by maximizing over compatible masks."
  }
}
