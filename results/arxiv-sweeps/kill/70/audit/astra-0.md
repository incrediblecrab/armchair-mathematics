{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “Let G be a bridgeless cubic graph. If G is not 3-edge-colourable, we call it a snark. The resistance of G, denoted r(G), is the minimum number of edges which can be removed from G in order to render G 3-edge-colourable. The flow resistance of G, denoted rf (G), is the minimum number of zero edges in a 4-flow of G. Fiol et al. conjectured that rf (G) ≤ r(G). This was disproved in [4].”",
  "reason": "The extraction uses the standard signed integer 4-flow convention and respects §2, Preliminaries: “In this paper, we only consider simple graphs (no parallel edges or loops)”. The edge list replaces each of the Petersen graph’s 15 edges by two diamonds in series, giving a simple cubic graph with 10 + 15×8 = 130 vertices and 15×13 = 195 edges; every edge lies on a cycle, so none is a bridge. Contrary to the checker’s warning, the colouring deletes (17,1) and (57,6), uses the five internal colours b,c,a,c,b in each diamond with connector colour a and distinct colours a,b,c, and repeats no nonzero colour at any core vertex, so r(G) ≤ 2. Conservation forces the three connectors of each chain to carry the same value; those values form a 4-flow on the Petersen graph, which has no nowhere-zero 4-flow, so r_f(G) ≥ 3. This refutes the historical inequality, but its failure is already known: §1 says “This was disproved in [4].”",
  "check_next": "An explicit 4-flow with exactly three zeros would establish the checker’s claimed equality; the lower bound suffices for the refutation. Compare [4] and [5] before claiming that this particular 130-vertex graph was already published."}
