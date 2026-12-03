[
  {
    "idea": "Split the vertices of the paper’s dense degree-four example. Start with five independent pairs arranged cyclically, with all four edges between consecutive pairs. Replace each vertex by an edge, assigning two old incidences to each end. This gives 3^10 labeled choices of a simple cubic graph on 20 vertices.",
    "why": "Before splitting, all 20 edges are pairwise within line-graph distance two. The question is whether any split preserves enough overlapping conflicts to defeat both ordinary matchings. The quotation itself is historical, and [9] settles the one-matching question affirmatively; these searches target only (1²,2⁴), where the log favors colorability.",
    "compute": "Take one split per orbit under the base graph’s automorphisms. Rebuild L(G) for each split. Use exactly one of six colors per edge, banning equal ordinary colors at distance one and equal strong colors at distances one and two. Do not prescribe colors on the ten new edges.",
    "progress_signal": "A checked coloring per orbit rules out the entire family. A negative result needs the split choices, the resulting edge list, and a checked UNSAT proof for the unrestricted formula."
  },
  {
    "idea": "Test the order-44 census of cyclically 4-edge-connected snarks of oddness four for a global parity obstruction rather than a local conflict clique.",
    "why": "The two ordinary matchings cover at most 42 of the 66 edges. If neither is perfect, each has size at most 21. If one is perfect, its complementary factor has at least four odd cycles, so the other matching has size at most 20. The four induced matchings must therefore cover at least 24 edges and hit every odd cycle.",
    "compute": "Select four disjoint independent sets in L(G)² whose union meets every vertex of G. The residual graph then has maximum degree two. Whenever a solution leaves an odd cycle, add the clause that some edge of that cycle must be selected. A residual graph with no odd cycle splits into two ordinary matchings by alternation.",
    "progress_signal": "Each rejected solution yields a verifiable odd-cycle clause, not merely a failed perfect matching. Exhaustion gives an explicit census graph, a list of valid clauses, and a checkable UNSAT proof; a surviving solution gives all six color classes."
  },
  {
    "idea": "Look for a single rooted graph whose three identical copies are incompatible at a cubic hub. Subdivide one edge of a girth-at-least-five, cyclically 4-edge-connected snark on 18, 20, or 22 vertices. Join the subdivision vertex of each of three copies to one new hub. The resulting orders are 58, 64, and 70.",
    "why": "Each copy has odd order, so a perfect matching would need all three hub edges. This tests graphs outside the spanning-factor search and reaches the paper’s size cutoff. Unlike a failed clean-stub test, the hub has an exact obstruction criterion.",
    "compute": "For each base-edge orbit, give one copy a pendant stub at its subdivision vertex. Test whether the stub can be ordinary (A), strong (S), or strong with at most one other incident strong edge at its attachment (C). The triple is colorable exactly when C or (A and S): C permits three distinct strong hub colors, reserving the fourth for the lobes; A and S permit two ordinary hub colors and one strong. Conversely, an all-strong hub requires C at each lobe, and a mixed hub requires both A and S.",
    "progress_signal": "A false value of C or (A and S), evaluated as a single Boolean expression, identifies a specific base graph and edge to expand. Confirm it with a checked unrestricted UNSAT proof on the full triple. Failure of C alone is not evidence of a counterexample."
  }
]
