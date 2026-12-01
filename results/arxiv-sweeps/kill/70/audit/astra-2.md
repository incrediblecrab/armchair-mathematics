{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1 Introduction (unnumbered conjecture, attributed to [6]): “Let G be a bridgeless cubic graph. If G is not 3-edge-colourable, we call it a snark. The resistance of G, denoted r(G), is the minimum number of edges which can be removed from G in order to render G 3-edge-colourable. The flow resistance of G, denoted rf (G), is the minimum number of zero edges in a 4-flow of G. Fiol et al. conjectured that rf (G) ≤ r(G).”",
  "reason": "§2 Preliminaries specifies “we only consider simple graphs (no parallel edges or loops)”, and the extraction uses the standard integer 4-flow convention. The edge list replaces each of the Petersen graph’s 15 edges by two diamonds in series, giving a simple cubic graph with 10 + 15·8 = 130 vertices and 15·13 = 195 edges; every edge lies on a triangle or a lifted Petersen cycle, so none is a bridge. Conservation forces the three connectors of each chain to carry the same value, and these values form a 4-flow on the Petersen graph; since that graph has no nowhere-zero 4-flow, at least one chain has three zero connectors. The supplied colouring assigns colour 3 to both (89,6) and (6,114), but the replacement colouring below proves r(G) ≤ 2 < 3 ≤ r_f(G). §1 Introduction explicitly says “This was disproved in [4].” The disproof is known; that passage does not identify this particular 130-vertex graph.",
  "check_next": "To verify the two-deletion bound, give the 15 chains, in listed order, connector colours (3,1,2,1,3,3,2,1,3,3,2,1,2,1,3). In each diamond give the edge shared by its triangles the connector colour and alternate the other two colours on its outer 4-cycle. Delete (17,1) and (57,6) and check that the surviving colours are distinct at each core vertex."
}
