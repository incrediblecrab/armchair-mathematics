{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1 Introduction (unnumbered): “Let G be a bridgeless cubic graph.” “The resistance of G, denoted r(G), is the minimum number of edges which can be removed from G in order to render G 3-edge-colourable. The flow resistance of G, denoted rf (G), is the minimum number of zero edges in a 4-flow of G. Fiol et al. conjectured that rf (G) ≤ r(G).”",
  "reason": "The disproof, though not necessarily this particular graph, is already recorded in §1 Introduction: “This was disproved in [4].” §2 Preliminaries specifies “simple graphs (no parallel edges or loops)”, and the extraction uses the standard signed integer 4-flow convention. Replacing each of the 15 Petersen edges by a two-diamond chain gives 10 + 15·8 = 130 vertices and 15·13 = 195 edges; the graph is simple and cubic, and every edge lies on a cycle. Independently of the checker’s colouring warning, assign the chains link colours 312133213321213 in order, omit links (17,1) and (57,6), and give each diamond’s cross-edge its link colour and its two length-two paths the other colours in opposite orders: this gives a proper colouring after two deletions. Conservation forces the three link values on each chain to agree, so they induce a 4-flow on the Petersen graph; since it has no nowhere-zero 4-flow, at least one chain contributes three zeros, proving r_f(G) ≥ 3 > 2 ≥ r(G).",
  "check_next": "To resolve the colouring warning, compare each 13-entry block with the stated colouring and check the surviving incidences at core vertices 0–9. Consult [4] before attributing this exact 130-vertex construction to it; an explicit flow with exactly three zeros is needed only for the checker’s stronger equality."
}
