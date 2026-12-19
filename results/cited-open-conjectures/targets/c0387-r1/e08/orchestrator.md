{
  "action": "deepen",
  "reason": "Test edge polytopes of chordal bipartite graphs. Chordal bipartiteness guarantees a regular unimodular flag triangulation by the Ohsugi–Hibi theorem, and duplicating vertices preserves chordal bipartiteness. This lets the search vary the Ehrhart numerator without risking the triangulation obstruction that eliminated earlier negative examples.",
  "hypothesis": {
    "idea": "An asymmetric blowup of a twin-free chordal bipartite graph may have a negative higher γ-coefficient. Replace each vertex by independent twins and each edge by the complete bipartite graph between its two classes. Use P(G)=conv{e_u+e_v : uv is an edge} in its induced affine lattice.",
    "why": "For a 2-connected blowup with n vertices on each side, all coordinate inequalities are facets. The only possible Gorenstein translate is therefore the all-ones vector in nP. Keeping exactly the blowups where it has lattice distance one from every remaining facet certifies Gorensteinness and fixes the numerator degree at n−1. Thus n≥5 reaches the first coefficient that could be negative.",
    "compute": "Start with twin-free chordal bipartite cores on at most five vertices per side and unequal class multiplicities giving 5≤n≤12. Screen for 2-connectivity and unit slack in the primitive Hall facets. For L(k), enumerate class totals a_i,b_j, each side summing to k, satisfying the core Hall inequalities. Weight each feasible pair by ∏_i binom(a_i+m_i−1,m_i−1) ∏_j binom(b_j+q_j−1,q_j−1), where m_i,q_j are the class sizes. Extract every γ_i exactly; do not treat non-real roots as a hit. For any negative, independently recount on the expanded graph and output the core, multiplicities, numerator, and a lifting realizing the squarefree quadratic initial ideal."
  }
}
